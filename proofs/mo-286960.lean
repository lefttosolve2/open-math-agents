import OMAStatements.S_mo_286960

namespace M286960
open Matrix OMA.S_mo_286960

theorem gen {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (hM : M.det ≠ 0) :
    ∃ l : List (Gate n), (l.map gateMatrix).prod = M := by
  apply diagonal_transvection_induction_of_det_ne_zero
    (fun N => ∃ l : List (Gate n), (l.map gateMatrix).prod = N) M hM
  · intro D hD
    refine ⟨[], ?_⟩
    rw [det_diagonal, Finset.prod_ne_zero_iff] at hD
    have : D = fun _ => 1 := funext fun i => by
      have h2 : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
      exact h2 _ (hD i (Finset.mem_univ _))
    subst this
    simp
  · intro t
    have h2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    rcases h2 t.c with h | h
    · refine ⟨[], ?_⟩
      simp [TransvectionStruct.toMatrix, h]
    · refine ⟨[⟨(t.i, t.j), t.hij⟩], ?_⟩
      simp [TransvectionStruct.toMatrix, h, gateMatrix]
  · rintro A B - - ⟨l1, rfl⟩ ⟨l2, rfl⟩
    exact ⟨l1 ++ l2, by simp⟩

theorem col_fixed {n : ℕ} (k : Fin n) : ∀ l : List (Gate n), (∀ g ∈ l, g.val.2 ≠ k) →
    ∀ i, (l.map gateMatrix).prod i k = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) i k := by
  intro l
  induction l with
  | nil => intro _ i; simp
  | cons g l ih =>
    intro hl i
    have hN := ih (fun g' hg' => hl g' (List.mem_cons_of_mem _ hg'))
    have hg := hl g List.mem_cons_self
    rw [List.map_cons, List.prod_cons, mul_apply]
    simp_rw [hN]
    rw [← mul_apply, mul_one]
    simp [gateMatrix, transvection, single_apply]
    exact fun _ => hg

theorem sol : ∀ (n : ℕ) (F : Type*) [Field F] [Algebra (ZMod 2) F]
    (b : Module.Basis (Fin n) (ZMod 2) F) (r : F), r ≠ 0 →
    ∃ l : List (Gate n), (l.map gateMatrix).prod = scalarMatrix b r ∧
      l.length < 2 ^ (n * n) ∧
      (∀ m : List (Gate n), (m.map gateMatrix).prod = scalarMatrix b r → l.length ≤ m.length) ∧
      (r ≠ 1 → n ≤ l.length) := by
  classical
  intro n F _ _ b r hr
  have hdet : (scalarMatrix b r).det ≠ 0 := by
    have h1 : scalarMatrix b r * scalarMatrix b r⁻¹ = 1 := by
      unfold scalarMatrix
      rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id b]
      congr 1
      ext x
      simp [mul_inv_cancel_left₀ hr]
    intro h0
    have := congrArg det h1
    rw [det_mul, h0, zero_mul, det_one] at this
    exact zero_ne_one this
  have hex : ∃ k, ∃ l : List (Gate n), (l.map gateMatrix).prod = scalarMatrix b r ∧ l.length = k :=
    let ⟨l, hl⟩ := gen _ hdet; ⟨_, l, hl, rfl⟩
  obtain ⟨l, hl, hlen⟩ := Nat.find_spec hex
  have hmin : ∀ m : List (Gate n), (m.map gateMatrix).prod = scalarMatrix b r →
      l.length ≤ m.length := fun m hm => hlen ▸ Nat.find_min' hex ⟨m, hm, rfl⟩
  refine ⟨l, hl, ?_, hmin, ?_⟩
  · by_contra hcon
    push Not at hcon
    let f : Fin (l.length + 1) → Matrix (Fin n) (Fin n) (ZMod 2) :=
      fun k => ((l.take k).map gateMatrix).prod
    have hcard : Fintype.card (Matrix (Fin n) (Fin n) (ZMod 2)) < Fintype.card (Fin (l.length + 1)) := by
      rw [Fintype.card_congr (Matrix.of (m := Fin n) (n := Fin n) (α := ZMod 2)).symm]
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul]
      omega
    obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    have key : ∀ x y : Fin (l.length + 1), x < y → f x = f y → False := by
      intro x y hlt hfe
      have := hmin (l.take x ++ l.drop y) (by
        rw [List.map_append, List.prod_append]
        change f x * _ = _
        rw [hfe, ← hl, ← List.prod_append, ← List.map_append, List.take_append_drop])
      simp only [List.length_append, List.length_take, List.length_drop] at this
      have := x.isLt; have := y.isLt
      have : (x : ℕ) < y := hlt
      omega
    rcases lt_or_gt_of_ne hxy with h | h
    · exact key x y h hf
    · exact key y x h hf.symm
  · intro hr1
    have hall : ∀ k : Fin n, k ∈ (l.map fun g => g.val.2).toFinset := by
      intro k
      by_contra hk
      apply hr1
      have hk' : ∀ g ∈ l, g.val.2 ≠ k := by
        intro g hg he
        apply hk
        rw [List.mem_toFinset, List.mem_map]
        exact ⟨g, hg, he⟩
      have hcol := col_fixed k l hk'
      rw [hl] at hcol
      have hrep : b.repr (r * b k) = b.repr (b k) := by
        ext i
        have := hcol i
        simp only [scalarMatrix, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply] at this
        rw [this, b.repr_self, Finsupp.single_apply, one_apply]
        rcases eq_or_ne i k with h | h
        · simp [h]
        · simp [h, h.symm]
      have h2 := b.repr.injective hrep
      have hbk := b.ne_zero k
      have : (r - 1) * b k = 0 := by rw [sub_mul, h2, one_mul, sub_self]
      rcases mul_eq_zero.mp this with h | h
      · exact sub_eq_zero.mp h
      · exact absurd h hbk
    calc n = (Finset.univ : Finset (Fin n)).card := by simp
      _ ≤ (l.map fun g => g.val.2).toFinset.card := Finset.card_le_card fun k _ => hall k
      _ ≤ (l.map fun g => g.val.2).length := List.toFinset_card_le _
      _ = l.length := List.length_map _

end M286960

theorem OMA.solution : type_of% @OMA.S_mo_286960.main := M286960.sol
