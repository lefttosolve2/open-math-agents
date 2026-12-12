import OMAStatements.S_mo_112504
import Mathlib

open OMA.S_mo_112504

namespace OMA.P_mo_112504

inductive OddForm {R : Type*} [CommRing R] (E : R → Prop) (S : List R) : R → Prop
  | zero : OddForm E S 0
  | gen {x} : x ∈ S → OddForm E S x
  | add {x y} : OddForm E S x → OddForm E S y → OddForm E S (x + y)
  | mul {x y} : E x → OddForm E S y → OddForm E S (x * y)

theorem evenFinite {k R : Type*} [CommRing k] [CommRing R] (φ : k →+* R)
    (Z : Z2GradedAlgebra φ) (h : IsFinitelyGeneratedSub φ (fun _ => True)) :
    IsFinitelyGeneratedSub φ Z.even := by
  classical
  obtain ⟨S, _, hS⟩ := h
  choose e o he ho heq using Z.decomp
  let U := S.map e
  let V := S.map o
  let T := U ++ V.flatMap (fun x => V.map (fun y => x * y))
  let E := GeneratedBy φ T
  let O := OddForm E V
  have hv {x} (hx : x ∈ V) : Z.odd x := by
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
    exact ho s
  have ht (x) (hx : x ∈ T) : Z.even x := by
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
      exact he s
    · obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      exact Z.odd_mul_odd (hv ha) (hv hb)
  have hE {x} (hx : E x) : Z.even x := by
    induction hx with
    | scalar c => exact Z.scalar_even c
    | gen hs => exact ht _ hs
    | add _ _ hx hy => exact Z.even_add hx hy
    | mul _ _ hx hy => exact Z.even_mul_even hx hy
  have hO {x} (hx : O x) : Z.odd x := by
    induction hx with
    | zero => simpa using Z.even_mul_odd (Z.scalar_even 0) (ho 0)
    | gen hs => exact hv hs
    | add _ _ hx hy => exact Z.odd_add hx hy
    | mul h _ hy => exact Z.even_mul_odd (hE h) hy
  have pair {x y} (hx : x ∈ V) (hy : O y) : E (x * y) := by
    induction hy with
    | zero => simpa using (GeneratedBy.scalar (φ := φ) (S := T) 0)
    | gen hy =>
      exact GeneratedBy.gen (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨x, hx, List.mem_map.mpr ⟨_, hy, rfl⟩⟩))
    | add _ _ ha hb => simpa only [mul_add] using GeneratedBy.add ha hb
    | mul h _ hy => simpa only [mul_left_comm x] using GeneratedBy.mul h hy
  have oddprod {x y} (hx : O x) (hy : O y) : E (x * y) := by
    induction hx with
    | zero => simpa using (GeneratedBy.scalar (φ := φ) (S := T) 0)
    | gen hx => exact pair hx hy
    | add _ _ ha hb => simpa only [add_mul] using GeneratedBy.add ha hb
    | mul h _ hx => simpa only [mul_assoc] using GeneratedBy.mul h hx
  have split {x} (hx : GeneratedBy φ S x) : ∃ a b, E a ∧ O b ∧ x = a + b := by
    induction hx with
    | scalar c => exact ⟨φ c, 0, .scalar c, .zero, (add_zero _).symm⟩
    | gen hs =>
      exact ⟨e _, o _, .gen (List.mem_append_left _ (List.mem_map.mpr ⟨_, hs, rfl⟩)),
        .gen (List.mem_map.mpr ⟨_, hs, rfl⟩), heq _⟩
    | add _ _ hx hy =>
      obtain ⟨a, b, ha, hb, rfl⟩ := hx
      obtain ⟨c, d, hc, hd, rfl⟩ := hy
      exact ⟨a + c, b + d, .add ha hc, .add hb hd, by ring⟩
    | mul _ _ hx hy =>
      obtain ⟨a, b, ha, hb, rfl⟩ := hx
      obtain ⟨c, d, hc, hd, rfl⟩ := hy
      exact ⟨a * c + b * d, a * d + c * b, .add (.mul ha hc) (oddprod hb hd),
        .add (.mul ha hd) (.mul hc hb), by ring⟩
  refine ⟨T, ht, ?_⟩
  intro x hx
  obtain ⟨a, b, ha, hb, rfl⟩ := split (hS x trivial)
  have hneg : Z.even (-a) := by simpa using Z.even_mul_even (Z.scalar_even (-1)) (hE ha)
  have hbe : Z.even b := by
    simpa using Z.even_add hneg hx
  simpa [Z.disjoint b hbe (hO hb)] using ha

theorem valuationInfinite {k R : Type*} [CommRing k] [CommRing R] (φ : k →+* R)
    (P : R → Prop) (slope bound : ℕ) (h : Nonempty (GradedValuationSubalgebra φ P slope bound)) :
    ¬ IsFinitelyGeneratedSub φ P := by
  classical
  obtain ⟨G⟩ := h
  rintro ⟨S, hS, gen⟩
  have dec (s : R) : ∃ f : List (ℕ × R), P s →
      (∀ p ∈ f, G.piece p.1 p.2) ∧ s = (f.map Prod.snd).sum := by
    by_cases hs : P s
    · obtain ⟨f, hf⟩ := G.piece_decomp s hs
      exact ⟨f, fun _ => hf⟩
    · exact ⟨[], fun h => (hs h).elim⟩
  choose f hf using dec
  let all := S.flatMap f
  let C := (all.map Prod.fst).sum + 1
  let W (m : ℕ) (x : R) := x ≠ 0 → (C * slope + 1) * m ≤ C * G.val x
  let Q (p : ℕ × R) := G.piece p.1 p.2 ∧ W p.1 p.2
  let F (x : R) := ∃ l : List (ℕ × R), (∀ p ∈ l, Q p) ∧ x = (l.map Prod.snd).sum
  have wAdd {m x y} (hx : W m x) (hy : W m y) : W m (x + y) := by
    intro hn
    by_cases h₁ : x = 0
    · simpa [h₁] using hy (by simpa [h₁] using hn)
    by_cases h₂ : y = 0
    · simpa [h₂] using hx (by simpa [h₂] using hn)
    rcases le_total (G.val x) (G.val y) with hle | hle
    · exact (hx h₁).trans (Nat.mul_le_mul_left C (by simpa [min_eq_left hle] using G.val_add h₁ h₂ hn))
    · exact (hy h₂).trans (Nat.mul_le_mul_left C (by simpa [min_eq_right hle] using G.val_add h₁ h₂ hn))
  have fAdd {x y} (hx : F x) (hy : F y) : F (x + y) := by
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a ++ b, fun p hp => (List.mem_append.mp hp).elim (ha p) (hb p), by simp⟩
  have oneMul {p : ℕ × R} (hp : Q p) {y} (hy : F y) : F (p.2 * y) := by
    obtain ⟨l, hl, rfl⟩ := hy
    refine ⟨l.map (fun q => (p.1 + q.1, p.2 * q.2)), ?_, ?_⟩
    · intro r hr
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
      refine ⟨G.piece_mul hp.1 (hl q hq).1, ?_⟩
      intro hn
      have hx := hp.2 (fun h => hn (show p.2 * q.2 = 0 by rw [h, zero_mul]))
      have hy := (hl q hq).2 (fun h => hn (show p.2 * q.2 = 0 by rw [h, mul_zero]))
      change (C * slope + 1) * (p.1 + q.1) ≤ C * G.val (p.2 * q.2)
      rw [G.val_mul hn, Nat.mul_add, Nat.mul_add]
      exact Nat.add_le_add hx hy
    · simpa only [List.map_map, Function.comp_def] using
        (List.sum_map_mul_left l Prod.snd p.2).symm
  have fMul {x y} (hx : F x) (hy : F y) : F (x * y) := by
    obtain ⟨l, hl, rfl⟩ := hx
    induction l with
    | nil => exact ⟨[], by simp, by simp⟩
    | cons p l ih =>
      simpa only [List.map_cons, List.sum_cons, add_mul] using
        fAdd (oneMul (hl p (by simp)) hy) (ih fun q hq => hl q (by simp [hq]))
  have generated {x} (hx : GeneratedBy φ S x) : F x := by
    induction hx with
    | scalar c =>
      refine ⟨[(0, φ c)], ?_, by simp⟩
      simp only [List.mem_singleton, forall_eq]
      exact ⟨G.scalar_piece c, fun _ => by simp⟩
    | gen hs =>
      rename_i s
      obtain ⟨hpiece, heq⟩ := hf s (hS s hs)
      refine ⟨f s, fun p hp => ⟨hpiece p hp, ?_⟩, heq⟩
      intro hn
      have hb : p.1 ≤ C := Nat.le_succ_of_le
        (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr
          ⟨p, List.mem_flatMap.mpr ⟨s, hs, hp⟩, rfl⟩))
      by_cases hm : p.1 = 0
      · simp [hm]
      have hpos := G.excess_pos (m := p.1) (by omega) (hpiece p hp) hn
      have hscaled := Nat.mul_le_mul_left C hpos
      change (C * slope + 1) * p.1 ≤ C * G.val p.2
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      rw [Nat.mul_add, Nat.mul_one] at hscaled
      omega
    | add _ _ hx hy => exact fAdd hx hy
    | mul _ _ hx hy => exact fMul hx hy
  obtain ⟨m, hm, x, hp, hn, hv⟩ := G.sharp (C * bound + 1)
  obtain ⟨l, hl, heq⟩ := generated (gen x (G.piece_sub hp))
  have hneg : G.piece m (-x) := by
    simpa using G.piece_mul (G.scalar_piece (-1)) hp
  have hdirect := G.piece_direct ((m, -x) :: l)
    (fun p h => (List.mem_cons.mp h).elim (fun h => h ▸ hneg) (fun h => (hl p h).1))
    (by simp [← heq]) m
  have eq : ((l.filter fun p => p.1 == m).map Prod.snd).sum = x := by
    apply eq_of_sub_eq_zero
    simpa [sub_eq_add_neg, add_comm] using hdirect
  have sumW (a : List (ℕ × R)) (ha : ∀ p ∈ a, p.1 = m ∧ Q p) :
      W m (a.map Prod.snd).sum := by
    induction a with
    | nil => exact fun h => (h rfl).elim
    | cons p a ih =>
      obtain ⟨he, hq⟩ := ha p (by simp)
      exact wAdd (he ▸ hq.2) (ih fun q hq => ha q (by simp [hq]))
  have hw := sumW (l.filter fun p => p.1 == m) (fun p h => by
    have hh := List.mem_filter.mp h
    exact ⟨by simpa using hh.2, hl p hh.1⟩)
  rw [eq] at hw
  have hlow := hw hn
  change (C * slope + 1) * m ≤ C * G.val x at hlow
  have hhigh := Nat.mul_le_mul_left C hv
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hlow
  rw [Nat.mul_add] at hhigh
  omega

end OMA.P_mo_112504

open OMA.P_mo_112504

theorem OMA.solution : type_of% @OMA.S_mo_112504.main := by
  have hd : intPair classL classC' = -3 := by decide +kernel
  have hc : intPair classC' classC' = -3 := by decide +kernel
  refine ⟨⟨?_, ?_, ?_, ?_, hc, ?_, ?_, ?_, hd, ?_, ?_, ?_, ?_⟩,
    evenFinite, valuationInfinite, ?_⟩
  all_goals try decide +kernel
  · intro m k _
    have h : intPair (fun i => (m : ℤ) * classL i - (k : ℤ) * classC' i) classC' =
        (m : ℤ) * intPair classL classC' - (k : ℤ) * intPair classC' classC' := by
      simp only [intPair, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_sub, mul_assoc]
      ring
    rw [h, hd, hc]
    ring
  · intro k R _ _ φ Z h
    have hv := valuationInfinite φ Z.even 1 1 h
    exact ⟨hv, fun hfg => hv (evenFinite φ Z hfg)⟩
