module

public import Zpq.Interference

@[expose] public section
namespace Zpq.Game.Selection
open Finset
noncomputable section

variable {M R : Type} [DecidableEq M] [DecidableEq R]

abbrev World (M R : Type) := M → Equiv.Perm R

/-- A first query reveals the private row name. Signing may expose the
entire permutation for that message, after which it cannot be tested. -/
inductive Search (M R : Type) [DecidableEq M] [DecidableEq R] :
    (M → Finset R) → Finset M → ℕ → Type where
  | stop {seen closed q} : Search M R seen closed q
  | skip {seen closed q} (next : Search M R seen closed q) : Search M R seen closed (q+1)
  | release {seen closed q} (m : M)
      (next : Equiv.Perm R → Search M R seen (insert m closed) q) : Search M R seen closed q
  | test {seen closed q} (m : M) (r : R) (active : m ∉ closed) (fresh : r ∉ seen m)
      (next : R → Search M R (Function.update seen m (insert r (seen m))) closed q) :
      Search M R seen closed (q+1)

variable {seen : M → Finset R} {closed : Finset M} {q : ℕ}

def score (target : M → Option R) (w : World M R) {seen : M → Finset R}
    {closed : Finset M} {q : ℕ} (p : Search M R seen closed q) : ℚ := match p with
  | .stop => 0
  | .skip k => score target w k
  | .release m k => score target w (k (w m))
  | .test m r _ _ k => if target m = some (w m r) then 1 else score target w (k (w m r))

def swap (m : M) (a b : R) (w : World M R) :=
  Function.update w m ((Equiv.swap a b).trans (w m))

variable {domain : Finset M}

def Stable (domain : Finset M) (S : Finset (World M R)) (seen : M → Finset R) (closed : Finset M) :=
  ∀ m ∈ domain, m ∉ closed → ∀ a ∉ seen m, ∀ b ∉ seen m, ∀ w ∈ S, swap m a b w ∈ S

private theorem twice (m : M) (a b : R) (w : World M R) :
    swap m a b (swap m a b w) = w := by
  funext j
  by_cases h : j = m
  · subst j; ext x; simp [swap]
  · simp [swap,h]

def hit (v : Option R) (x : R) : ℚ := if v = some x then 1 else 0

variable [Fintype R]

/-- Count the permutations still possible at a transcript. No division by
the mass of the transcript is needed, even for an impossible branch. -/
theorem exchangeable {S : Finset (World M R)} (stable : Stable domain S seen closed)
    {m : M} (dm : m ∈ domain) (active : m ∉ closed) {r : R} (fresh : r ∉ seen m) (v : Option R) :
    ((seen m)ᶜ.card : ℚ) * (∑ w ∈ S, hit v (w m r)) ≤ S.card := by
  have same (b : R) (hb : b ∈ (seen m)ᶜ) :
      (∑ w ∈ S, hit v (w m r)) = ∑ w ∈ S, hit v (w m b) := by
    have h := stable m dm active r fresh b (mem_compl.mp hb)
    apply sum_bij' (fun w _ => swap m r b w) (fun w _ => swap m r b w) h h
      (fun w _ => twice m r b w) (fun w _ => twice m r b w)
    intro w _
    simp [swap]
  rw [← nsmul_eq_mul, ← sum_const, sum_congr rfl same, sum_comm]
  refine le_trans (b := ∑ _w ∈ S, (1:ℚ)) (sum_le_sum ?_) (by simp)
  intro w _
  cases v with
  | none => simp [hit]
  | some t =>
    simp only [hit, Option.some.injEq, ← Equiv.symm_apply_eq (w m)]
    simp [Finset.sum_ite_eq]
    split <;> norm_num

omit [DecidableEq M] [DecidableEq R] [Fintype R] in
private theorem splitMass {A : Type} [DecidableEq A] (S : Finset (World M R))
    (label : World M R → A) (f g : World M R → ℚ)
    (bound : ∀ a, (∑ w ∈ S with label w = a, f w) ≤ ∑ w ∈ S with label w = a, g w) :
    (∑ w ∈ S, f w) ≤ ∑ w ∈ S, g w := by
  have sub : ∀ w ∈ S, label w ∈ S.image label := fun w hw => mem_image_of_mem _ hw
  rw [← sum_fiberwise_of_maps_to sub f, ← sum_fiberwise_of_maps_to sub g]
  exact sum_le_sum fun a _ => bound a

private theorem releaseStable {S : Finset (World M R)} (h : Stable domain S seen closed)
    (m : M) (p : Equiv.Perm R) :
    Stable domain {w ∈ S | w m = p} seen (insert m closed) := by
  intro j dj hj a ha b hb w hw
  simp only [mem_insert, not_or] at hj
  obtain ⟨hw,eq⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨h j dj hj.2 a ha b hb w hw, by simp [swap,Ne.symm hj.1,eq]⟩

omit [Fintype R] in
private theorem testStable {S : Finset (World M R)} (h : Stable domain S seen closed)
    (m : M) (r x : R) :
    Stable domain {w ∈ S | w m r = x} (Function.update seen m (insert r (seen m))) closed := by
  intro j dj hj a ha b hb w hw
  obtain ⟨hw,eq⟩ := mem_filter.mp hw
  by_cases e : j = m
  · subst j
    simp only [Function.update_self, mem_insert, not_or] at ha hb
    exact mem_filter.mpr ⟨h m dj hj a ha.2 b hb.2 w hw, by
      simp [swap,Equiv.swap_apply_of_ne_of_ne (Ne.symm ha.1) (Ne.symm hb.1),eq]⟩
  · simp only [Function.update_of_ne e] at ha hb
    exact mem_filter.mpr ⟨h j dj hj a ha b hb w hw, by simp [swap,Ne.symm e,eq]⟩

omit [Fintype R] in
private theorem score_le (target : M → Option R) (w : World M R)
    (p : Search M R seen closed q) : score target w p ≤ 1 := by
  induction p with
  | stop => simp [score]
  | skip _ ih => exact ih
  | release m _ ih => exact ih (w m)
  | test m r _ _ _ ih => rw [score]; split <;> [exact le_rfl; exact ih _]

private theorem step {n q : ℕ} (lt : q+1 < n) (mass hits : ℚ)
    (h : (n : ℚ) * hits ≤ mass) :
    hits + (mass - hits) * ((q:ℚ) / (n-1:ℚ)) ≤ mass * (((q:ℚ)+1) / n) := by
  have pos : (0:ℚ) < n := by exact_mod_cast (by omega : 0 < n)
  have more : (q:ℚ)+1 < n := by exact_mod_cast lt
  have d : (0:ℚ) < n-1 := by linarith
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr more.le)]

/-- A strategy has finite support even though messages are arbitrary byte strings. -/
def messages {seen : M → Finset R} {closed : Finset M} {q : ℕ}
    (p : Search M R seen closed q) : Finset M := match p with
  | .stop => ∅
  | .skip k => messages k
  | .release m k => insert m (univ.biUnion fun x => messages (k x))
  | .test m _ _ _ k => insert m (univ.biUnion fun x => messages (k x))

/-- S is a transcript class. The mass is unnormalized, so zero-probability
answers and adaptively chosen messages need no exceptional treatment. -/
theorem remaining (target : M → Option R) (p : Search M R seen closed q)
    (cover : messages p ⊆ domain)
    (S : Finset (World M R)) (stable : Stable domain S seen closed) (n : ℕ)
    (lt : q < n) (room : ∀ m, n ≤ (seen m)ᶜ.card) :
    (∑ w ∈ S, score target w p) ≤ ∑ _w ∈ S, (q:ℚ) / n := by
  induction p generalizing S n with
  | stop => simp only [score]; exact sum_le_sum fun _ _ => by positivity
  | skip k ih =>
    exact (ih cover S stable n (by omega) room).trans (sum_le_sum fun _ _ =>
      div_le_div_of_nonneg_right (by simp) (by positivity))
  | release m k ih =>
    refine splitMass S (fun w => w m) _ _ fun a => ?_
    have sub : messages (k a) ⊆ domain := by
      rw [messages] at cover
      exact fun _ hy => cover (mem_insert_of_mem (mem_biUnion.mpr ⟨a,mem_univ _,hy⟩))
    refine le_trans ?_ (ih a sub _ (releaseStable stable m a) n lt room)
    exact sum_le_sum fun w hw => by simp [score,(mem_filter.mp hw).2]
  | @test seen closed q m r active fresh k ih =>
    let d := (q:ℚ) / ((n:ℚ)-1)
    let cost := fun w : World M R => hit (target m) (w m r) + (1-hit (target m) (w m r))*d
    have room' (j : M) :
        n-1 ≤ (Function.update seen m (insert r (seen m)) j)ᶜ.card := by
      have old := room j
      by_cases e : j = m
      · subst j
        simp only [Function.update_self, card_compl, card_insert_of_notMem fresh] at *
        omega
      · rw [Function.update_of_ne e]; omega
    refine le_trans (b := ∑ w ∈ S, cost w) ?_ ?_
    · refine splitMass S (fun w => w m r) _ _ fun a => ?_
      by_cases h : target m = some a
      · exact sum_le_sum fun w hw => by simp [score,cost,hit,(mem_filter.mp hw).2,h]
      · have branch : messages (k a) ⊆ domain := by
          rw [messages] at cover
          exact fun _ hy => cover (mem_insert_of_mem (mem_biUnion.mpr ⟨a,mem_univ _,hy⟩))
        have sub := ih a branch _ (testStable stable m r a) (n-1) (by omega) room'
        rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at sub
        refine le_trans ?_ (sub.trans ?_)
        · exact sum_le_sum fun w hw => by simp [score,(mem_filter.mp hw).2,h]
        · exact sum_le_sum fun w hw => by simp [cost,hit,(mem_filter.mp hw).2,h,d]
    · have charge := exchangeable stable (cover (by simp [messages])) active fresh (target m)
      have nn : 0 ≤ ∑ w ∈ S, hit (target m) (w m r) := by
        apply sum_nonneg; intros; unfold hit; split <;> norm_num
      have bound := (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (room m) : (n:ℚ) ≤ _) nn).trans charge
      simp only [cost, sum_add_distrib, ← sum_mul, sum_sub_distrib, sum_const,
        nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
      exact step lt _ _ bound

open scoped Classical in
def worlds (domain : Finset M) : Finset (World M R) :=
  univ.image fun w : (↥domain → Equiv.Perm R) => fun m => if h : m ∈ domain then w ⟨m,h⟩ else 1

private theorem world_mem (w : World M R) :
    w ∈ worlds domain ↔ ∀ m ∉ domain, w m = 1 := by
  classical
  constructor
  · intro h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    intro m hm
    simp [hm]
  · intro h
    refine mem_image.mpr ⟨fun m => w m, mem_univ _, ?_⟩
    funext m
    split <;> [rfl; exact (h m ‹_›).symm]

theorem worlds_pos (domain : Finset M) :
    0 < (worlds domain : Finset (World M R)).card :=
  card_pos.mpr ⟨fun _ => 1, (world_mem _).mpr (by simp)⟩

def risk (domain : Finset M) (target : M → Option R) (p : Search M R (fun _ => ∅) ∅ q) : ℚ :=
  let S : Finset (World M R) := worlds domain
  (∑ w ∈ S, score target w p) / S.card

theorem adaptive [Nonempty R] (target : M → Option R) (p : Search M R (fun _ => ∅) ∅ q)
    (cover : messages p ⊆ domain) :
    risk domain target p ≤ (q:ℚ) / Fintype.card R := by
  let S : Finset (World M R) := worlds domain
  have pos : 0 < S.card := worlds_pos _
  change (∑ w ∈ S, score target w p) / S.card ≤ _
  rw [div_le_iff₀ (by positivity), mul_comm]
  by_cases lt : q < Fintype.card R
  · have stable : Stable domain S (fun _ => ∅) ∅ := by
      intro m dm _ a _ b _ w hw
      apply (world_mem _).mpr
      intro j hj
      have ne : j ≠ m := by rintro rfl; contradiction
      simpa only [swap, Function.update_of_ne ne] using (world_mem _).mp hw j hj
    simpa using remaining target p cover S stable _ lt (by simp)
  · have h := sum_le_sum (s := S) (fun w _ => score_le target w p)
    have one : (1:ℚ) ≤ (q:ℚ) / Fintype.card R := by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact_mod_cast le_of_not_gt lt
    simpa using h.trans (sum_le_sum (fun _ _ => one))

end
end Zpq.Game.Selection
end
