import BonsaiProof.Compression.LiteReceipt

/-!
# Observing selections during an adaptive interaction

Each entry is attached to the original question and response. Erasure
commutes with the complete interaction, so both the cache and the query
budget are unchanged.
-/

open OracleComp OracleSpec ENNReal

namespace BonsaiProof.Compression.Lite.Receipt

open BonsaiSpec.Scheme BonsaiSpec.Lite BonsaiSpec.Security.Compression
  BonsaiSpec.Security.Lite SchemeGame ProfileTables ROM

abbrev Sign := BonsaiSpec.Security.Games.signSpec
abbrev Row (p : Profile) := ((t : Sign.Domain) × Sign.Range t) × Option (Entry p)
abbrev Log (p : Profile) := List (Row p)

variable {α : Type} (p : Profile) (k : p.Key)

def monitor : QueryImpl Adv (WriterT (Log p) (OracleComp Spec)) :=
  (tagImpl compSpec false).liftTarget (WriterT (Log p) (OracleComp Spec)) +
  (⟨fun q => WriterT.mk do
     let z ← tagged true (sign p hashes k q.1 q.2 : OracleComp gameSpec _)
     return (z.1, [(⟨q,z.1⟩, z.2)])⟩ : QueryImpl Sign (WriterT (Log p) (OracleComp Spec)))

def strip (z : α × Log p) : α × QueryLog Sign := (z.1, z.2.map Prod.fst)

theorem question (t : Adv.Domain) :
    strip p <$> (monitor p k t).run = (record (ofProfile p) k t).run := by
  rcases t with t | q
  · simp [monitor, record, strip]
  · erw [SchemeGame.record, QueryImpl.add_apply_inr, QueryImpl.run_withLogging_apply]
    change _ = (do
      let z ← tagged true (p.sign hashes k q.1 q.2 : OracleComp gameSpec _)
      return (z, ([⟨q,z⟩] : QueryLog Sign)))
    rw [← sign_eq]
    simp [strip, tagged]

theorem erase (a : OracleComp Adv α) :
    strip p <$> (simulateQ (monitor p k) a).run =
      (simulateQ (record (ofProfile p) k) a).run := by
  induction a using OracleComp.inductionOn with
  | pure x => simp [strip]
  | query_bind t f ih =>
    rw [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind', simulateQ_bind, simulateQ_spec_query,
      WriterT.run_bind', ← question, map_bind, bind_map_left]
    refine bind_congr fun y => ?_
    simp only [strip, ← ih, Functor.map_map, Prod.map, List.map_append]

abbrev Answer := Bool × Bytes × Bytes × Bytes

def watch (A : Adversary) : OracleComp Spec (Answer × Log p) :=
  (simulateQ (monitor p k) (inspectOutput (ofProfile p) A k.public)).run

def pack (z : Answer × Log p) : Transcript (ofProfile p) :=
  ⟨k,z.1.2.1,z.1.2.2.1,z.1.2.2.2,z.1.1,z.2.map Prod.fst⟩

theorem play_eq (A : Adversary) : pack p k <$> watch p k A = play (ofProfile p) A k := by
  unfold play watch
  rw [← erase, bind_map_left, bind_pure_comp]
  rfl

theorem budget {A : Adversary} {q n : ℕ} (ha : (ofProfile p).QueryBound A q n) :
    ProfileB.owned.B (q + n * ProfileB.signCost p) (watch p k A) := by
  have h := ProfileB.play_cost p ha k
  rw [← play_eq] at h
  exact (isQueryBoundP_map_iff _ _ _).mp h


open SchemeGame.FixedTrace

variable (g : Table)

def Accurate (l : Log p) : Prop :=
  ∀ r ∈ l, r.2 = (sign p (atHash g) k r.1.1.1 r.1.1.2).run.2

theorem accurate (a : OracleComp Adv α) {s : Cache} {z : (α × Log p) × Cache}
    (hz : z ∈ support (FixedTrace.run g (simulateQ (monitor p k) a).run s)) :
    Accurate p k g z.1.2 := by
  induction a using OracleComp.inductionOn generalizing s z with
  | pure x =>
    simp [FixedTrace.run] at hz
    simp [hz, Accurate]
  | query_bind t f ih =>
    rw [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind', FixedTrace.bind] at hz
    obtain ⟨⟨⟨r, log⟩, u⟩, hu, hz⟩ := hz
    simp only [FixedTrace.run, simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    intro row hr
    rcases List.mem_append.mp hr with hm | hm
    · rcases t with t | ⟨ctx, M⟩
      · simp [monitor, FixedTrace.run] at hu
        obtain ⟨_, _, _, _, rfl, _⟩ := hu
        cases hm
      · simp [monitor, FixedTrace.run] at hu
        obtain ⟨w, hw, he⟩ := hu
        have hv := value g (a := sign p hashes k ctx M) (o := true) (s := s)
          (z := ((r,w),u)) hw _ (sign_at p k g ctx M)
        rw [← he, List.mem_singleton] at hm
        subst row
        exact congrArg Prod.snd hv
    · exact ih r hy row hm

def Observed (S : Node18) (l : Log profile) (paid : List (Bool × CQ)) : Prop :=
  ∃ row ∈ l, ∃ e, row.2 = some e ∧ (false, .blake2b (outer e.R S e.I)) ∈ paid

theorem prepared (sk : profile.Key) {z : Answer × Log profile} {s t : Cache}
    {A : Adversary} (hz : (z,t) ∈ support (FixedTrace.run g (watch profile sk A) s))
    (hp : DigestTrace.Prepared g (pack profile sk z) t) :
    Observed sk.S z.2 (pF t).log := by
  obtain ⟨ctx,M,msg,c,R,D,hq,hm,hc,hp⟩ := hp
  simp only [pack, QueryLog.wasQueried_eq_decide_mem_map_fst, List.map_map,
    decide_eq_true_eq, List.mem_map] at hq
  obtain ⟨r,hr,he⟩ := hq
  have ha := accurate profile sk g _ hz r hr
  change r.1.1 = (ctx,M) at he
  rw [he] at ha
  obtain ⟨I,hi,rfl⟩ := selected profile sk g ctx M msg hm c R D hc
  exact ⟨r,hr,_,ha.trans hi,List.mem_filter.mpr ⟨hp,rfl⟩⟩


def annotated (A : Adversary) (sk : profile.Key) :
    OracleComp Spec (Transcript scheme × Log profile) :=
  (fun z => (pack profile sk z,z.2)) <$> watch profile sk A

def event (z : (Transcript scheme × Log profile) × List (Bool × CQ)) :=
  Observed (Profile.Key.S z.1.1.key) z.1.2 z.2

variable (mode : Mode) (A : Adversary)

def game := tagged true (scheme.keyGen mode) >>= annotated A

theorem project : Prod.fst <$> game mode A = capture scheme mode A := by
  erw [game, capture, map_bind]
  refine bind_congr fun k => ?_
  erw [annotated, Functor.map_map]
  exact play_eq profile k A

theorem dominates :
    Pr{let z ← transcriptAt scheme g mode A}[DigestTrace.Prepared g z.1 z.2] ≤
      Pr{let z ← recordedAt g (game mode A)}[event (z.1, (pF z.2).log)] := by
  have he : transcriptAt scheme g mode A =
      (fun z => (z.1.1,z.2)) <$> recordedAt g (game mode A) := by
    rw [transcriptAt, ← project, recordedAt, recordedAt, simulateQ_map, StateT.run_map, simulateQ_map]
  rw [he, prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun z hz hp => ?_
  erw [game, FixedTrace.bind] at hz
  obtain ⟨⟨sk,s⟩, -, hz⟩ := hz
  simp only [annotated, FixedTrace.run, simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hz
  obtain ⟨⟨y,t⟩, hy, rfl⟩ := hz
  exact prepared g sk (z := y) hy hp

/-- Real prepared digests can be charged after replacing the two keys.
The annotation costs no additional compression, even for repeated
questions and failed signing requests. -/
theorem prepared_le {q n : ℕ} (ha : scheme.QueryBound A q n) :
    (avg fun g => Pr{let z ← transcriptAt scheme g mode A}[DigestTrace.Prepared g z.1 z.2]) ≤
      Pr{let z ← Master.execute (Master.independent mode (annotated A)) OwnedCache.empty}[
        event (z.1, (pF z.2).log)] +
      Master.error (ProfileB.setup profile + (q + n * ProfileB.signCost profile)) := by
  have h := (owned_eq_tables (game mode A)).prEvent_eq fun z => event (z.1, (pF z.2).log)
  rw [prEvent_table_bind] at h
  refine (avg_mono fun g => dominates g mode A).trans (h.ge.trans ?_)
  exact Master.expand mode (annotated A)
    (fun sk => ProfileB.owned.map _ (budget profile sk ha)) event

end BonsaiProof.Compression.Lite.Receipt
