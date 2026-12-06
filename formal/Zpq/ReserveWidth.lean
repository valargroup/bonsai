module

public import Zpq.ReadOnly

@[expose] public section
namespace Zpq.Game.Selection.Reserve
open ByteTrace
noncomputable section
open scoped Classical

theorem everyForall (d : Coins α) (p : α → β → Prop) (h : ∀ i, Every (fun a => p a i) d) :
    Every (fun a => ∀ i, p a i) d := by
  induction d with
  | result => exact h
  | draw _ _ ih => exact fun j => ih j (fun i => h i j)

theorem everyPair (d : Coins α) {p q : α → Prop} (hp : Every p d) (hq : Every q d) :
    Every (fun a => p a ∧ q a) d := by
  induction d with
  | result => exact ⟨hp,hq⟩
  | draw _ _ ih => exact fun j => ih j (hp j) (hq j)

theorem everyFirst (d : Coins α) {p : α → Prop} (h : Every p d) : p (first d) := by
  induction d with
  | result => exact h
  | draw _ _ ih => exact ih _ (h _)

theorem hasWidth (n : ℕ) : Every (fun x => ∃ b : Block n, x = bytesOf b) (sampleBytes n) := by
  let f := fun x => if ∃ b : Block n, x = bytesOf b then (0:ℚ) else 1
  have eq : expect (sampleBytes n) f = 0 := by
    rw [bytes_uniform]
    have zero (b : Block n) : f (bytesOf b) = 0 := ite_eq_left ⟨b,rfl⟩
    simp [zero]
  have pos (x) : 0 ≤ f x := by unfold f; split <;> norm_num
  simpa [f] using (zeroEvery _ f pos).mp eq

def Full (pool : Pool) : Prop := ∀ a key, ∃ b : Block a.width, read pool a key = bytesOf b

theorem fillFull (is : List Cell) : Every Full (fill is) := by
  refine everyForall _ _ (fun a => everyForall _ _ (fun key => ?_))
  let i := Cell.hash a key
  have law (f : Bytes → ℚ) :
      expect (sampleBytes a.width) f =
      expect ((fill is).bind fun p => (take i p).bind fun z => .result (α := Bytes) z.1) f := by
    simp only [expect_bind,expect]
    rw [takeLaw i is (fun v _ => f v)]
    simp only [expect_const]
    rfl
  have h := transfer _ _ law _ (hasWidth a.width)
  rw [everyBind] at h
  refine everyMap _ h (fun p hp => ?_)
  rw [everyBind] at hp
  exact everyFirst _ hp

structure Widths (x : Sample) : Prop where
  master : x.master.length = 20
  prf : x.prf.length = 20
  seed : x.seed.length = 20
  pool : Full x.pool

attribute [local irreducible] sampleBytes session scope fill
theorem sampleWidths (mode : Mode) (a : Bytes → Strategy s q) :
    Every Widths (sample mode a) := by
  have twenty : Every (fun b => b.length = 20) (sampleBytes 20) :=
    everyMap _ (hasWidth 20) (by rintro _ ⟨b,rfl⟩; exact bytes_length _)
  unfold sample seeded
  rw [everyBind]
  refine everyMap _ twenty (fun u hu => ?_)
  rw [everyBind]
  refine everyMap _ twenty (fun l hl => ?_)
  rw [everyBind]
  refine everyMap _ twenty (fun seed hs => ?_)
  rw [everyBind]
  exact everyMap _ (fillFull _) (fun p hp => ⟨hu,hl,hs,hp⟩)

def publicCell : Cell → Bool
  | .hash .blake2b (1 :: _) => false
  | _ => true

theorem peek_public (pool : Pool) (i : Cell) (ok : publicCell i = true) :
    peek (publicPool pool) i = peek pool i := by
  change peek (pool.filter fun row => publicCell row.1) i = _
  unfold peek
  induction pool with
  | nil => rfl
  | cons row tail ih =>
    obtain ⟨j,v⟩ := row
    by_cases eq : j = i
    · subst j
      simp only [List.filter_cons,ok,↓reduceIte,take,↓reduceDIte,first]
    · cases h : publicCell j <;>
        simp only [List.filter_cons,h,Bool.false_eq_true,↓reduceIte,take,eq,↓reduceDIte,
          first_bind,first,ih]

theorem source_coins (mode : Mode) (x : Sample) (pos b : ℕ) :
    peek x.pool (.toss pos b) = (source mode x).base.coins pos b :=
  (peek_public x.pool (.toss pos b) rfl).symm

theorem block_read {pool : Pool} (hp : Full pool) (key : Bytes) :
    bytesOf (block pool key) = read pool .blake2b key := by
  obtain ⟨v,h⟩ := hp .blake2b key
  exact (congrArg bytesOf (block_exact h)).trans h.symm

theorem keyed_prefix {pool : Pool} (hp : Full pool) (key : Bytes) (π : Equiv.Perm Name) :
    ∃ r : Name, (read pool .keyed key).take 20 = encode r ∧
      (render π (read pool .keyed key)).take 20 = encode (π.symm r) := by
  obtain ⟨v,h⟩ := hp .keyed key
  obtain ⟨⟨r,tail⟩,eq⟩ := joinReply.surjective v
  change read pool .keyed key = bytesOf (n := 64) v at h
  rw [h,← eq,joined,rendered]
  refine ⟨r,?_,?_⟩ <;> simpa only [encode_length] using
    List.take_left (l₁ := encode _) (l₂ := bytesOf tail)

end
end Zpq.Game.Selection.Reserve
end
