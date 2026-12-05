import OMAStatements.S_mo_237252
import Mathlib

namespace OMA.Aux237252

open Matrix OMA.S_mo_237252

def aM : Matrix (Fin 4) (Fin 4) ℤ := !![1,1,0,0; 0,1,0,0; 0,0,1,0; 0,0,0,1]
def aM' : Matrix (Fin 4) (Fin 4) ℤ := !![1,-1,0,0; 0,1,0,0; 0,0,1,0; 0,0,0,1]
def bM : Matrix (Fin 4) (Fin 4) ℤ := !![-1,0,0,0; 0,1,0,0; 0,0,1,1; 0,0,0,1]
def bM' : Matrix (Fin 4) (Fin 4) ℤ := !![-1,0,0,0; 0,1,0,0; 0,0,1,-1; 0,0,0,1]

def a : GL (Fin 4) ℤ := ⟨aM, aM', by decide, by decide⟩
def b : GL (Fin 4) ℤ := ⟨bM, bM', by decide, by decide⟩

theorem rel : a * b * a = b := by
  apply Units.ext
  show aM * bM * aM = bM
  decide

def SProp (M : Matrix (Fin 4) (Fin 4) ℤ) : Prop :=
  (∀ i j : Fin 4, j < i → M i j = 0) ∧ M 1 1 = 1 ∧ M 2 2 = 1 ∧ M 3 3 = 1 ∧
    M 0 0 = (if Even (M 2 3) then 1 else -1)

theorem SProp_one : SProp 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact Matrix.one_apply_ne hij.ne'
  · simp
  · simp
  · simp
  · simp

theorem SProp_aM : SProp aM := by
  refine ⟨?_, by decide, by decide, by decide, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl
  · rw [if_pos (by decide)]; decide
theorem SProp_aM' : SProp aM' := by
  refine ⟨?_, by decide, by decide, by decide, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl
  · rw [if_pos (by decide)]; decide
theorem SProp_bM : SProp bM := by
  refine ⟨?_, by decide, by decide, by decide, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl
  · rw [if_neg (by decide)]; decide
theorem SProp_bM' : SProp bM' := by
  refine ⟨?_, by decide, by decide, by decide, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl
  · rw [if_neg (by decide)]; decide

theorem mul23 {M M' : Matrix (Fin 4) (Fin 4) ℤ} (h : SProp M) (h' : SProp M') :
    (M * M') 2 3 = M 2 3 + M' 2 3 := by
  obtain ⟨hl, h1, h2, h3, h0⟩ := h
  obtain ⟨hl', h1', h2', h3', h0'⟩ := h'
  have e20 := hl 2 0 (by decide)
  have e21 := hl 2 1 (by decide)
  rw [Matrix.mul_apply, Fin.sum_univ_four, e20, e21, h2, h3']
  ring

theorem SProp_mul {M M' : Matrix (Fin 4) (Fin 4) ℤ} (h : SProp M) (h' : SProp M') :
    SProp (M * M') := by
  have k23 := mul23 h h'
  obtain ⟨hl, h1, h2, h3, h0⟩ := h
  obtain ⟨hl', h1', h2', h3', h0'⟩ := h'
  have e10 := hl 1 0 (by decide)
  have e20 := hl 2 0 (by decide)
  have e21 := hl 2 1 (by decide)
  have e30 := hl 3 0 (by decide)
  have e31 := hl 3 1 (by decide)
  have e32 := hl 3 2 (by decide)
  have e10' := hl' 1 0 (by decide)
  have e20' := hl' 2 0 (by decide)
  have e21' := hl' 2 1 (by decide)
  have e30' := hl' 3 0 (by decide)
  have e31' := hl' 3 1 (by decide)
  have e32' := hl' 3 2 (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd hij (by decide)
        | simp [Matrix.mul_apply, Fin.sum_univ_four, e10, e20, e21, e30, e31, e32,
            e10', e20', e21', e30', e31', e32']
  · simp [Matrix.mul_apply, Fin.sum_univ_four, e10, e21', e31', h1, h1']
  · simp [Matrix.mul_apply, Fin.sum_univ_four, e20, e21, e32', h2, h2']
  · simp [Matrix.mul_apply, Fin.sum_univ_four, e30, e31, e32, h3, h3']
  · have k00 : (M * M') 0 0 = M 0 0 * M' 0 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_four, e10', e20', e30']
    rw [k00, k23, h0, h0']
    by_cases hp : Even (M 2 3) <;> by_cases hp' : Even (M' 2 3) <;>
      simp [hp, hp', Int.even_add]

def S : Submonoid (GL (Fin 4) ℤ) where
  carrier := {g | SProp (g : Matrix (Fin 4) (Fin 4) ℤ)}
  one_mem' := SProp_one
  mul_mem' := by
    intro x y hx hy
    exact SProp_mul hx hy

def G : Subgroup (GL (Fin 4) ℤ) := Subgroup.closure {a, b}

theorem mem_S_of_mem_G {g : GL (Fin 4) ℤ} (hg : g ∈ G) :
    SProp (g : Matrix (Fin 4) (Fin 4) ℤ) := by
  have hle : G.toSubmonoid ≤ S := by
    rw [G, Subgroup.closure_toSubmonoid, Submonoid.closure_le]
    rintro x (hx | hx)
    · rcases hx with rfl | rfl
      · exact SProp_aM
      · exact SProp_bM
    · rw [Set.mem_inv] at hx
      rcases hx with hx | hx
      · have : x = a⁻¹ := by rw [← hx, inv_inv]
        rw [this]; exact SProp_aM'
      · have : x = b⁻¹ := by rw [← hx, inv_inv]
        rw [this]; exact SProp_bM'
  exact hle hg

def U (k : ℤ) : GL (Fin 2) ℤ :=
  ⟨!![1, k; 0, 1], !![1, -k; 0, 1],
    by simp [Matrix.one_fin_two],
    by simp [Matrix.one_fin_two]⟩

theorem U_zero : U 0 = 1 := by
  apply Units.ext
  show (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) = 1
  simp [Matrix.one_fin_two]

theorem U_add (k l : ℤ) : U (k + l) = U k * U l := by
  apply Units.ext
  show (!![1, k + l; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) = !![1, k; 0, 1] * !![1, l; 0, 1]
  simp [add_comm]

theorem U_entry (k : ℤ) : (U k : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = k := rfl

theorem U_unitri (k : ℤ) : IsUpperUnitriangular (U k : Matrix (Fin 2) (Fin 2) ℤ) := by
  intro i j hji
  fin_cases i <;> fin_cases j <;> first | exact absurd hji (by decide) | rfl

def psi : G →* GL (Fin 2) ℤ where
  toFun g := U ((g.1 : Matrix (Fin 4) (Fin 4) ℤ) 2 3)
  map_one' := by
    show U ((1 : Matrix (Fin 4) (Fin 4) ℤ) 2 3) = 1
    rw [Matrix.one_apply_ne (by decide), U_zero]
  map_mul' := by
    intro x y
    show U (((x.1 : Matrix (Fin 4) (Fin 4) ℤ) * (y.1 : Matrix (Fin 4) (Fin 4) ℤ)) 2 3) = _
    rw [mul23 (mem_S_of_mem_G x.2) (mem_S_of_mem_G y.2), U_add]

theorem psi_apply (g : G) : psi g = U ((g.1 : Matrix (Fin 4) (Fin 4) ℤ) 2 3) := rfl

theorem unip_Q : IsUnip ℤ (G ⧸ psi.ker) := by
  refine ⟨2, QuotientGroup.kerLift psi, QuotientGroup.kerLift_injective psi, ?_⟩
  intro γ
  induction γ using QuotientGroup.induction_on with
  | H g =>
    rw [QuotientGroup.kerLift_mk, psi_apply]
    exact U_unitri _

theorem unip_N : IsUnip ℤ psi.ker := by
  refine ⟨4, (Subgroup.subtype G).comp (Subgroup.subtype psi.ker), ?_, ?_⟩
  · intro x y hxy
    exact Subtype.ext (Subtype.ext hxy)
  · intro γ
    have hk : psi γ.1 = 1 := γ.2
    have h23 : ((γ.1.1 : GL (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℤ) 2 3 = 0 := by
      have := congrArg (fun u : GL (Fin 2) ℤ => (u : Matrix (Fin 2) (Fin 2) ℤ) 0 1) hk
      simpa [psi_apply, U_entry] using this
    obtain ⟨hl, h1, h2, h3, h0⟩ := mem_S_of_mem_G γ.1.2
    rw [h23, if_pos (by decide)] at h0
    show IsUpperUnitriangular ((γ.1.1 : GL (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℤ)
    intro i j hji
    rcases hji.lt_or_eq with hlt | heq
    · rw [hl i j hlt, if_neg hlt.ne']
    · subst heq
      rw [if_pos rfl]
      fin_cases j
      · exact h0
      · exact h1
      · exact h2
      · exact h3

theorem key {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℤ) (hX : IsUpperUnitriangular X)
    (hY : IsUpperUnitriangular Y) (h : X * Y * X = Y) : X = 1 := by
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin m) (Fin m) ℤ, A = X - 1 := ⟨_, rfl⟩
  have hAl : ∀ i j : Fin m, j ≤ i → A i j = 0 := by
    intro i j hji
    rw [hA, Matrix.sub_apply, hX i j hji, Matrix.one_apply, sub_self]
  have hYd : ∀ i, Y i i = 1 := fun i => by simpa using hY i i le_rfl
  have hYl : ∀ i j : Fin m, j < i → Y i j = 0 := fun i j hji => by
    have := hY i j hji.le
    rw [if_neg hji.ne'] at this
    exact this
  have hXA : X = 1 + A := by rw [hA]; abel
  have hrel : A * Y + Y * A + A * Y * A = 0 := by
    have h1 : (1 + A) * Y * (1 + A) = Y := by rw [← hXA]; exact h
    have h2 : (1 + A) * Y * (1 + A) = Y + (A * Y + Y * A + A * Y * A) := by noncomm_ring
    rw [h2] at h1
    exact add_eq_left.mp h1
  have claim : ∀ n, ∀ i j : Fin m, (j : ℕ) = i + n → A i j = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i j hij
      have hz : ∀ k l : Fin m, (l : ℕ) < k + n → A k l = 0 := by
        intro k l hkl
        by_cases hle : l ≤ k
        · exact hAl k l hle
        · have hlt : (k : ℕ) < l := by
            have := not_le.mp hle
            exact this
          exact ih ((l : ℕ) - k) (by omega) k l (by omega)
      have e1 : (A * Y) i j = A i j := by
        rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · rw [hYd, mul_one]
        · intro k _ hkj
          rcases lt_or_gt_of_ne hkj with hlt | hgt
          · have hlt' : (k : ℕ) < j := hlt
            rw [hz i k (by omega), zero_mul]
          · rw [hYl k j hgt, mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      have e2 : (Y * A) i j = A i j := by
        rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · rw [hYd, one_mul]
        · intro k _ hki
          rcases lt_or_gt_of_ne hki with hlt | hgt
          · rw [hYl i k hlt, zero_mul]
          · have hgt' : (i : ℕ) < k := hgt
            rw [hz k j (by omega), mul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      have e3 : (A * Y * A) i j = 0 := by
        rw [Matrix.mul_apply]
        apply Finset.sum_eq_zero
        intro l _
        by_cases hlj : j ≤ l
        · rw [hAl l j hlj, mul_zero]
        · have hlt : (l : ℕ) < j := not_le.mp hlj
          have hzero : (A * Y) i l = 0 := by
            rw [Matrix.mul_apply]
            apply Finset.sum_eq_zero
            intro k _
            by_cases hk : (k : ℕ) < i + n
            · rw [hz i k hk, zero_mul]
            · have hlk : l < k := by
                show (l : ℕ) < k
                omega
              rw [hYl k l hlk, mul_zero]
          rw [hzero, zero_mul]
      have hentry := congrFun (congrFun hrel i) j
      rw [Matrix.add_apply, Matrix.add_apply, e1, e2, e3, Matrix.zero_apply] at hentry
      omega
  have hA0 : A = 0 := by
    ext i j
    rw [Matrix.zero_apply]
    by_cases hji : j ≤ i
    · exact hAl i j hji
    · have hlt : (i : ℕ) < j := not_le.mp hji
      exact claim ((j : ℕ) - i) i j (by omega)
  rw [hXA, hA0, add_zero]

theorem not_unip_G : ¬ IsUnip ℤ G := by
  rintro ⟨m, f, hinj, huni⟩
  have ha : a ∈ G := Subgroup.subset_closure (by simp)
  have hb : b ∈ G := Subgroup.subset_closure (by simp)
  have hrel : (⟨a, ha⟩ : G) * ⟨b, hb⟩ * ⟨a, ha⟩ = ⟨b, hb⟩ := Subtype.ext rel
  have h1 : (f ⟨a, ha⟩ : Matrix (Fin m) (Fin m) ℤ) * f ⟨b, hb⟩ * f ⟨a, ha⟩ = f ⟨b, hb⟩ := by
    rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, hrel]
  have h2 := key _ _ (huni ⟨a, ha⟩) (huni ⟨b, hb⟩) h1
  have h3 : f ⟨a, ha⟩ = 1 := Units.ext h2
  have h4 : (⟨a, ha⟩ : G) = 1 := hinj (by rw [h3, map_one])
  have h5 : a = 1 := congrArg Subtype.val h4
  have h6 : (a : Matrix (Fin 4) (Fin 4) ℤ) 0 1 = (1 : Matrix (Fin 4) (Fin 4) ℤ) 0 1 := by
    rw [h5]; rfl
  rw [Matrix.one_apply_ne (by decide)] at h6
  exact absurd h6 (by decide)

end OMA.Aux237252

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_237252.main) := by
  intro h
  exact OMA.Aux237252.not_unip_G
    (h ℤ 4 le_rfl OMA.Aux237252.G OMA.Aux237252.psi.ker OMA.Aux237252.unip_N
      OMA.Aux237252.unip_Q)
