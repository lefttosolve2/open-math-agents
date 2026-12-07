import OMAReductions.R_oeis_a133568_R1
import Mathlib

namespace ArithmeticTuples
open OMA.S_oeis_a133568
open Finset Function

/-! Capacity proof for the hereditary-prefix step in A133568. The underlying
problem and the reduction to prefix maximality are due to the contributors credited
in the imported OMA modules. -/

/-- Values whose witness consumes a support satisfying the specified condition. -/
private def values {n : ℕ} (r : Fin n → ℕ) (P : Finset (Fin n) → Prop) : Set ℚ :=
  {x | ∃ s, P s ∧ Evaluates r s x}

private def level {n : ℕ} (row : Fin n → ℕ) : ℕ → Finset ℚ
  | 0 => univ.image (fun i => (row i : ℚ))
  | k+1 =>
    let a := level row k
    a ∪ (a ×ˢ a).biUnion (fun (x,y) => {x+y,x-y,x*y,x/y})

private theorem level_mono {n : ℕ} (row : Fin n → ℕ) : Monotone (level row) :=
  monotone_nat_of_le_succ fun _ => subset_union_left

private theorem level_combine {n : ℕ} {row : Fin n → ℕ} {s t : Finset (Fin n)}
    {x y z : ℚ} (hd : Disjoint s t) (hx : s.Nonempty ∧ x ∈ level row s.card)
    (hy : t.Nonempty ∧ y ∈ level row t.card) (hz : z ∈ ({x+y,x-y,x*y,x/y} : Finset ℚ)) :
    (s ∪ t).Nonempty ∧ z ∈ level row (s ∪ t).card := by
  have hs := card_pos.mpr hx.1
  have ht := card_pos.mpr hy.1
  refine ⟨hx.1.mono subset_union_left, ?_⟩
  rw [card_union_of_disjoint hd]
  let k := s.card + t.card - 1
  rw [show s.card + t.card = k+1 by dsimp [k]; omega]
  apply mem_union_right
  exact mem_biUnion.mpr ⟨(x,y), mem_product.mpr
    ⟨level_mono row (by dsimp [k]; omega) hx.2, level_mono row (by dsimp [k]; omega) hy.2⟩,hz⟩

private theorem bounded {n : ℕ} {r : Fin n → ℕ} {s : Finset (Fin n)} {q : ℚ}
    (h : Evaluates r s q) : s.Nonempty ∧ q ∈ level r s.card := by
  induction h with
  | input i =>
    exact ⟨by simp, level_mono r (Nat.zero_le _) (mem_image.mpr ⟨i,mem_univ _,rfl⟩)⟩
  | add h _ _ hx hy => exact level_combine h hx hy (by simp)
  | sub h _ _ hx hy => exact level_combine h hx hy (by simp)
  | mul h _ _ hx hy => exact level_combine h hx hy (by simp)
  | div h _ _ _ hx hy => exact level_combine h hx hy (by simp)

theorem values_finite {n : ℕ} (r : Fin n → ℕ) (P : Finset (Fin n) → Prop) :
    (values r P).Finite := by
  apply (level r n).finite_toSet.subset
  rintro q ⟨s,_,h⟩
  exact level_mono r (by simpa using card_le_univ s) (bounded h).2

/-- Move a witness along any injection of its input positions. -/
theorem embed {m n : ℕ} (e : Fin m ↪ Fin n) (r : Fin n → ℕ)
    {s : Finset (Fin m)} {q : ℚ} (h : Evaluates (r ∘ e) s q) :
    Evaluates r (s.map e) q := by
  induction h with
  | input i => simpa using Evaluates.input (values := r) (e i)
  | add hd _ _ ih jh => simpa only [map_union] using Evaluates.add ((disjoint_map _).2 hd) ih jh
  | sub hd _ _ ih jh => simpa only [map_union] using Evaluates.sub ((disjoint_map _).2 hd) ih jh
  | mul hd _ _ ih jh => simpa only [map_union] using Evaluates.mul ((disjoint_map _).2 hd) ih jh
  | div hd nz _ _ ih jh => simpa only [map_union] using Evaluates.div ((disjoint_map _).2 hd) nz ih jh

theorem drop_last {n : ℕ} {r : Fin (n+1) → ℕ} {s : Finset (Fin (n+1))} {q : ℚ}
    (h : Evaluates r s q) (hn : Fin.last n ∉ s) :
    ∃ t, Evaluates (r ∘ Fin.castSucc) t q ∧ t.map Fin.castSuccEmb = s := by
  induction h with
  | input i =>
    induction i using Fin.lastCases with
    | last => simp at hn
    | cast j => exact ⟨{j}, Evaluates.input (values := r ∘ Fin.castSucc) j, by simp⟩
  | add hd _ _ ih jh =>
    obtain ⟨s,hs,rfl⟩ := ih (fun h => hn (mem_union_left _ h))
    obtain ⟨t,ht,rfl⟩ := jh (fun h => hn (mem_union_right _ h))
    exact ⟨s ∪ t, Evaluates.add ((disjoint_map _).1 hd) hs ht, map_union _ _⟩
  | sub hd _ _ ih jh =>
    obtain ⟨s,hs,rfl⟩ := ih (fun h => hn (mem_union_left _ h))
    obtain ⟨t,ht,rfl⟩ := jh (fun h => hn (mem_union_right _ h))
    exact ⟨s ∪ t, Evaluates.sub ((disjoint_map _).1 hd) hs ht, map_union _ _⟩
  | mul hd _ _ ih jh =>
    obtain ⟨s,hs,rfl⟩ := ih (fun h => hn (mem_union_left _ h))
    obtain ⟨t,ht,rfl⟩ := jh (fun h => hn (mem_union_right _ h))
    exact ⟨s ∪ t, Evaluates.mul ((disjoint_map _).1 hd) hs ht, map_union _ _⟩
  | div hd nz _ _ ih jh =>
    obtain ⟨s,hs,rfl⟩ := ih (fun h => hn (mem_union_left _ h))
    obtain ⟨t,ht,rfl⟩ := jh (fun h => hn (mem_union_right _ h))
    exact ⟨s ∪ t, Evaluates.div ((disjoint_map _).1 hd) nz hs ht, map_union _ _⟩

private def prefixValues {n : ℕ} (r : Fin (n+1) → ℕ) : Set ℚ :=
  values r (fun s => Fin.last n ∉ s)

private def lastValues {n : ℕ} (r : Fin (n+1) → ℕ) : Set ℚ :=
  values r (fun s => Fin.last n ∈ s)

theorem prefix_eq {n : ℕ} (r : Fin (n+1) → ℕ) :
    prefixValues r = values (r ∘ Fin.castSucc) (fun _ => True) := by
  ext q
  constructor
  · rintro ⟨s,hn,hs⟩
    obtain ⟨t,ht,_⟩ := drop_last hs hn
    exact ⟨t,trivial,ht⟩
  · rintro ⟨t,_,ht⟩
    refine ⟨t.map Fin.castSuccEmb, ?_, embed Fin.castSuccEmb r ht⟩
    simp only [mem_map, not_exists, not_and]
    intro i _ hi
    exact (Fin.ne_of_lt (Fin.castSucc_lt_last i)) hi

theorem score_eq {n : ℕ} (r : Fin n → ℕ) :
    resultCount r = (values r (fun _ => True)).ncard := by
  simp [resultCount, values]

theorem split_values {n : ℕ} (r : Fin (n+1) → ℕ) :
    values r (fun _ => True) = prefixValues r ∪ lastValues r := by
  ext q
  constructor
  · rintro ⟨s,_,hs⟩
    by_cases h : Fin.last n ∈ s
    · exact Or.inr ⟨s,h,hs⟩
    · exact Or.inl ⟨s,h,hs⟩
  · rintro (⟨s,_,hs⟩|⟨s,_,hs⟩) <;> exact ⟨s,trivial,hs⟩

/-- At any tuple simultaneously maximizing both classes and separating them,
every global maximizer already maximizes its prefix. -/
theorem hereditary_of_capacity {n : ℕ} (g : Fin (n+1) → ℕ)
    (hg : ∀ i, 0 < g i)
    (hpre : ∀ t : Fin n → ℕ, (∀ i, 0 < t i) → resultCount t ≤ (prefixValues g).ncard)
    (hlast : ∀ t : Fin (n+1) → ℕ, (∀ i, 0 < t i) → (lastValues t).ncard ≤ (lastValues g).ncard)
    (hsep : Disjoint (prefixValues g) (lastValues g))
    {r : Fin (n+1) → ℕ} (hr : IsRow r) (t : Fin n → ℕ) (ht : ∀ i, 0 < t i) :
    resultCount t ≤ resultCount (r ∘ Fin.castSucc) := by
  have hdom := (hr.2 g hg).1
  rw [score_eq, split_values, Set.ncard_union_eq hsep (values_finite _ _) (values_finite _ _),
    score_eq, split_values] at hdom
  have hup := Set.ncard_union_le (prefixValues r) (lastValues r)
  have htail := hlast r hr.1
  have hhead := hpre t ht
  rw [score_eq (r ∘ Fin.castSucc), ← prefix_eq]
  omega

end ArithmeticTuples

namespace OMA.R_oeis_a133568_R1_H1_R1
open ArithmeticTuples OMA.S_oeis_a133568

/-- The powers of three separate exponent vectors of coordinate degree at most
two, as arise when comparing two multilinear fractions by cross multiplication. -/
private def testRow (k : ℕ) (i : Fin k) : ℕ := (2^(k+3))^(3^i.val)

private def sideValues {n : ℕ} (r : Fin (n+1) → ℕ) (useLast : Bool) : Set ℚ :=
  if useLast then lastValues r else prefixValues r

/-- On either side of the last-coordinate split, the explicit test row
realizes at least as many rational results as any positive specialization. -/
def H1 : Prop := ∀ n ≥ 5, ∀ r : Fin (n+1) → ℕ, (∀ i, 0 < r i) →
    ∀ side : Bool, (sideValues r side).ncard ≤ (sideValues (testRow (n+1)) side).ncard

/-- On the one explicit test row, an expression using the last input has a
different result from every expression avoiding it. -/
def H2 : Prop := ∀ n ≥ 5,
    Disjoint (prefixValues (testRow (n+1))) (lastValues (testRow (n+1)))

theorem main : H1 → H2 → OMA.R_oeis_a133568_R1.H1 := by
  intro hc hs n hn r hr
  refine ⟨fun i => hr.1 i.castSucc, fun t ht => ?_⟩
  apply hereditary_of_capacity (testRow (n+1)) (fun i => by unfold testRow; positivity)
      ?_ (fun v hv => hc n hn v hv true) (hs n hn) hr t ht
  intro u hu
  let w : Fin (n+1) → ℕ := Fin.lastCases 1 u
  have hw : ∀ i, 0 < w i := by
    intro i
    induction i using Fin.lastCases with
    | last => simp [w]
    | cast j => simpa [w] using hu j
  have hb := hc n hn w hw false
  change (prefixValues w).ncard ≤ _ at hb
  rw [prefix_eq, ← score_eq] at hb
  simpa [w, Function.comp_def, sideValues] using hb

end OMA.R_oeis_a133568_R1_H1_R1
