import OMAStatements.S_mo_477476
import Mathlib

open OMA.S_mo_477476
open scoped BigOperators

namespace OMA.P_mo_477476

instance (R : CharZeroDomain) : CommRing R.Carrier :=
  letI : Add R.Carrier := ⟨R.add⟩
  letI : Mul R.Carrier := ⟨R.mul⟩
  letI : Neg R.Carrier := ⟨R.neg⟩
  letI : Zero R.Carrier := ⟨R.zero⟩
  letI : One R.Carrier := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add R.add_left_neg R.mul_assoc
    R.mul_comm R.one_mul R.left_distrib

instance (R : CharZeroDomain) : NoZeroDivisors R.Carrier :=
  ⟨fun h => R.mul_eq_zero _ _ h⟩

variable (R : CharZeroDomain)

@[simp] lemma addR (a b : R.Carrier) : R.add a b = a + b := rfl
@[simp] lemma mulR (a b : R.Carrier) : R.mul a b = a * b := rfl
@[simp] lemma negR (a : R.Carrier) : R.neg a = -a := rfl
@[simp] lemma zeroR : R.zero = (0 : R.Carrier) := rfl
@[simp] lemma oneR : R.one = (1 : R.Carrier) := rfl

lemma sumR {n : Nat} (f : Fin n → R.Carrier) : sumFin R f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin, addR, ih, Fin.sum_univ_castSucc]

lemma castR (n : Nat) : natCast R n = (n : R.Carrier) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change R.add (natCast R n) R.one = ((n+1 : Nat) : R.Carrier)
    simp [ih]

lemma sizeR {n : Nat} (S : Fin n → Bool) :
    sumFin R (indicator R S) = natCast R (setSize S) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumFin, setSize, addR]
    change sumFin R (indicator R (fun i => S i.castSucc)) + _ = _
    rw [ih]
    simp only [castR, Nat.cast_add]
    cases h : S (Fin.last n) <;> simp [indicator, h, castR]

lemma memAll {n : Nat} (i : Fin n) : i ∈ allFin n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [allFin]
    · simp [allFin, ih j]

lemma evalR {n : Nat} (p : QuadPoly n R) (x : Fin n → R.Carrier) :
    evalQuad p x = (∑ i, ∑ j, p.quad i j * (x i * x j)) +
      (∑ j, p.lin j * x j) + p.const := by
  simp only [evalQuad, addR, mulR, sumR]

lemma vertexR {n : Nat} (i : Fin n) (x : Fin n → R.Carrier) :
    evalQuad (vertexQuadPoly R i) x = x i * (x i - 1) := by
  simp only [evalR, vertexQuadPoly, oneR, zeroR, negR, ite_and]
  simp_rw [ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp <;> ring

lemma edgeR {n : Nat} (u v : Fin n) (x : Fin n → R.Carrier) :
    evalQuad (edgeQuadPoly R u v) x = x u * x v := by
  simp [evalR, edgeQuadPoly, ite_and, ite_mul]

lemma evalSize {n : Nat} (k : Nat) (x : Fin n → R.Carrier) :
    evalQuad (sizeQuadPoly R k) x = sumFin R x - natCast R k := by
  simp [evalR, sizeQuadPoly, sumR, sub_eq_add_neg]

lemma sys {n : Nat} (G : OMA.S_mo_477476.SimpleGraph n) (k : Nat) (x : Fin n → R.Carrier) :
    IsSolution (misQuadSystem R G k) x ↔
      (∀ i, x i = 0 ∨ x i = 1) ∧
      (∀ u v, G.adj u v = true → x u * x v = 0) ∧ sumFin R x = natCast R k := by
  simp only [IsSolution, misQuadSystem, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_filter, List.mem_singleton, memAll, true_and, zeroR]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun u v huv => ?_, ?_⟩
    · have he := h _ (Or.inl (Or.inl ⟨i, rfl⟩))
      rw [vertexR, mul_eq_zero, sub_eq_zero] at he
      exact he
    · have he := h _ (Or.inl (Or.inr ⟨u, v, huv, rfl⟩))
      rwa [edgeR] at he
    · have he := h _ (Or.inr rfl)
      rwa [evalSize, sub_eq_zero] at he
  · rintro ⟨hv, he, hs⟩ p ((⟨i, rfl⟩ | ⟨u, v, huv, rfl⟩) | rfl)
    · rw [vertexR, mul_eq_zero, sub_eq_zero]; exact hv i
    · rw [edgeR]; exact he u v huv
    · rw [evalSize, sub_eq_zero]; exact hs

lemma correspondence {n : Nat} (G : OMA.S_mo_477476.SimpleGraph n) (k : Nat) :
    (∀ x, IsSolution (misQuadSystem R G k) x →
      ∃ S, IsIndependentSet G S ∧ setSize S = k ∧ x = indicator R S) ∧
    (∀ S, IsIndependentSet G S → setSize S = k →
      IsSolution (misQuadSystem R G k) (indicator R S)) := by
  classical
  have hne : (1 : R.Carrier) ≠ 0 := R.one_ne_zero
  constructor
  · intro x hx
    obtain ⟨hv, he, hs⟩ := (sys R G k x).mp hx
    let S : Fin n → Bool := fun i => decide (x i = 1)
    have hi : x = indicator R S := by
      funext i
      rcases hv i with h | h <;> simp [S, indicator, h, hne.symm]
    refine ⟨S, ?_, ?_, hi⟩
    · intro u v huv
      have hh := he u v huv
      rw [hi] at hh
      cases hu : S u <;> cases hv : S v <;> simp_all [indicator]
    · rw [hi, sizeR] at hs
      exact R.natCast_injective _ _ hs
  · intro S hi hk
    apply (sys R G k _).mpr
    refine ⟨fun i => ?_, fun u v huv => ?_, ?_⟩
    · cases h : S i <;> simp [indicator, h]
    · rcases hi u v huv with h | h <;> simp [indicator, h]
    · rw [sizeR, hk]

lemma diagR (a b : Fin 2 → Fin 2 → R.Carrier) (x : Fin 2 → R.Carrier) (i : Fin 2) :
    evalQuad (diagFamilyEq R a b i) x =
      (∑ j, a i j * (x i * x j)) + (∑ j, b i j * x j) + 1 := by
  fin_cases i <;> simp [evalR, diagFamilyEq, Fin.sum_univ_two]

lemma diagSol (a b : Fin 2 → Fin 2 → R.Carrier) (x : Fin 2 → R.Carrier) :
    IsSolution (diagFamilySystem R a b) x ↔ ∀ i, evalQuad (diagFamilyEq R a b i) x = 0 := by
  simp only [IsSolution, diagFamilySystem, List.mem_map, memAll, true_and, zeroR]
  constructor
  · intro h i; exact h _ ⟨i, rfl⟩
  · rintro h p ⟨i, rfl⟩; exact h i

end OMA.P_mo_477476

open OMA.P_mo_477476

theorem OMA.solution : type_of% @OMA.S_mo_477476.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R n G k
    refine ⟨(correspondence R G k).1, (correspondence R G k).2, ?_⟩
    intro S T h
    funext i
    have hh := congrFun h i
    have hn : (1 : R.Carrier) ≠ 0 := R.one_ne_zero
    cases hs : S i <;> cases ht : T i <;> simp_all [indicator, hn.symm]
  · intro R n G k x y hx hy hxy
    obtain ⟨S, _, _, rfl⟩ := (correspondence R G k).1 x hx
    obtain ⟨T, _, _, rfl⟩ := (correspondence R G k).1 y hy
    have hh : ∃ i, S i ≠ T i := by
      by_contra! h
      exact hxy (congrArg (indicator R) (funext h))
    obtain ⟨i, hi⟩ := hh
    refine ⟨i, ?_⟩
    cases hs : S i <;> cases ht : T i <;> simp_all [indicator, sub]
  · intro R x
    rw [diagSol]
    have he (i : Fin 2) : evalQuad (diagFamilyEq R (isolatedA R) (isolatedB R) i) x =
        (x i - 1) * (x i - 1) := by
      rw [diagR]
      fin_cases i <;> simp [isolatedA, isolatedB, Fin.sum_univ_two] <;> ring
    simp_rw [he, mul_eq_zero, or_self, sub_eq_zero]
    constructor
    · intro h; exact ⟨h 0, h 1⟩
    · rintro ⟨h0, h1⟩ i
      fin_cases i <;> assumption
  · intro R
    dsimp
    constructor
    · intro t
      rw [diagSol]
      intro i
      rw [diagR]
      fin_cases i <;> simp [sharedCompA, sharedCompB, Fin.sum_univ_two] <;> ring
    · intro t₁ t₂ h
      have hh := congrFun h (1 : Fin 2)
      have hc : natCast R t₁ = natCast R t₂ := by simpa using hh
      exact R.natCast_injective _ _ hc
  · constructor
    · let S : Fin 3 → Bool := fun i => i ≠ 1
      have hi : IsIndependentSet path3 S := by
        unfold IsIndependentSet
        decide
      have hs : setSize S = 2 := by decide
      exact ⟨_, (correspondence intDomain path3 2).2 S hi hs⟩
    · rintro ⟨x, hx⟩
      obtain ⟨S, hi, hs, _⟩ := (correspondence intDomain path3 3).1 x hx
      have h : ¬ ∃ S : Fin 3 → Bool, (∀ u v, path3.adj u v = true → S u = false ∨ S v = false) ∧ setSize S = 3 := by decide
      exact h ⟨S, hi, hs⟩
