import OMAStatements.S_mo_363869

namespace OMA.X_mo_363869
open OMA.S_mo_363869

def cnt (z : Fin 4 → Bool) : ℕ := (Finset.univ.filter (fun i => z i = true)).card

noncomputable def zb (x : Fin 4 → ℝ) : Fin 4 → Bool := fun i => decide (x i ≠ 0)

theorem sparse_iff (x : Fin 4 → ℝ) : ExactlySparse 2 x ↔ cnt (zb x) = 2 := by
  unfold ExactlySparse cnt zb
  have : Function.support x = ↑(Finset.univ.filter (fun i => x i ≠ 0)) := by ext; simp
  rw [this, Set.ncard_coe_finset]
  simp

def tab : Bool → Bool → Bool → Bool → (Fin 4 → ℤ) × (Fin 4 → ℤ)
  | true, true, true, true => (![-1, -1, 0, 0], ![0, 0, 0, 0])
  | true, true, true, false => (![-1, 1, 0, 0], ![0, 0, 0, 0])
  | true, true, false, true => (![-1, 1, 0, 0], ![0, 0, 0, 0])
  | true, true, false, false => (![-1, 0, 0, 0], ![0, 0, 1, 0])
  | true, false, true, true => (![-1, 0, 1, 0], ![0, 0, 0, 0])
  | true, false, true, false => (![-1, 0, 0, 0], ![0, 1, 0, 0])
  | true, false, false, true => (![-1, 0, 0, 0], ![0, 1, 0, 0])
  | true, false, false, false => (![1, 0, 0, 0], ![0, 1, 0, 0])
  | false, true, true, true => (![0, -1, 1, 0], ![0, 0, 0, 0])
  | false, true, true, false => (![0, -1, 0, 0], ![1, 0, 0, 0])
  | false, true, false, true => (![0, -1, 0, 0], ![1, 0, 0, 0])
  | false, true, false, false => (![0, 1, 0, 0], ![1, 0, 0, 0])
  | false, false, true, true => (![0, 0, -1, 0], ![1, 0, 0, 0])
  | false, false, true, false => (![0, 0, 1, 0], ![1, 0, 0, 0])
  | false, false, false, true => (![0, 0, 0, 1], ![1, 0, 0, 0])
  | false, false, false, false => (![0, 0, 0, 0], ![0, 0, 0, 0])

def al (p : Fin 4 → Bool) : Fin 4 → ℤ := (tab (p 0) (p 1) (p 2) (p 3)).1
def be (p : Fin 4 → Bool) : Fin 4 → ℤ := (tab (p 0) (p 1) (p 2) (p 3)).2

def ypat (p : Fin 4 → Bool) : Fin 4 → Bool :=
  fun i => (p i && decide (al p i ≠ 0)) || (!p i && decide (be p i ≠ 0))
def xpat (p : Fin 4 → Bool) : Fin 4 → Bool :=
  fun i => (p i && decide (al p i ≠ -1)) || (!p i && decide (be p i ≠ 0))

theorem pat_ok : ∀ p : Fin 4 → Bool, p ≠ (fun _ => false) →
    cnt (ypat p) = 2 ∧ cnt (xpat p) = 2 ∧ ∀ i, p i = true → be p i = 0 := by
  decide

theorem split (z : Fin 4 → ℝ) (hz : z ≠ 0) :
    ∃ x y : Fin 4 → ℝ, ExactlySparse 2 x ∧ ExactlySparse 2 y ∧ x - y = z := by
  set p := zb z with hp
  have hp0 : p ≠ (fun _ => false) := by
    intro h
    apply hz
    funext i
    have := congrFun h i
    simp [p, zb] at this
    simpa using this
  obtain ⟨hy, hx, hb⟩ := pat_ok p hp0
  refine ⟨fun i => (1 + (al p i : ℝ)) * z i + be p i, fun i => (al p i : ℝ) * z i + be p i,
    ?_, ?_, ?_⟩
  · rw [sparse_iff, ← hx]
    congr 1
    funext i
    by_cases hzi : z i = 0
    · have : p i = false := by simp [p, zb, hzi]
      simp [zb, xpat, hzi, this]
    · have : p i = true := by simp [p, zb, hzi]
      have hbi := hb i this
      simp only [zb, xpat, this, hbi, Int.cast_zero, add_zero]
      have : ((1 + (al p i : ℝ)) * z i ≠ 0) ↔ al p i ≠ -1 := by
        rw [mul_ne_zero_iff]
        simp only [hzi, ne_eq, not_false_eq_true, and_true]
        constructor
        · intro h h'; apply h; rw [h']; push_cast; ring
        · intro h h'; apply h; exact_mod_cast (show ((al p i : ℤ) : ℝ) = -1 by linarith)
      simp [this]
  · rw [sparse_iff, ← hy]
    congr 1
    funext i
    by_cases hzi : z i = 0
    · have : p i = false := by simp [p, zb, hzi]
      simp [zb, ypat, hzi, this]
    · have : p i = true := by simp [p, zb, hzi]
      have hbi := hb i this
      simp [zb, ypat, this, hbi, hzi]
  · funext i
    simp only [Pi.sub_apply]
    ring

def c1 : Fin 4 → Fin 2 := ![0, 1, 0, 1]
def c2 : Fin 4 → Fin 2 := ![0, 0, 1, 1]
def P (z : Fin 4 → Bool) : Bool := (z 0 && z 2) || (z 1 && z 3)

theorem F1' : ∀ z : Fin 4 → Bool, cnt z = 2 → ∀ c : Fin 2,
    (Finset.univ.filter (fun i => z i = true ∧ (if P z = true then c2 else c1) i = c)).card = 1 := by
  decide

theorem F1 (z : Fin 4 → Bool) (hz : cnt z = 2) (c : Fin 2) :
    ∃! i, z i = true ∧ (if P z = true then c2 else c1) i = c := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (F1' z hz c)
  refine ⟨a, ?_, fun j hj => ?_⟩
  · have : a ∈ Finset.univ.filter (fun i => z i = true ∧ (if P z = true then c2 else c1) i = c) := by
      rw [ha]; exact Finset.mem_singleton_self a
    exact (Finset.mem_filter.mp this).2
  · have : j ∈ Finset.univ.filter (fun i => z i = true ∧ (if P z = true then c2 else c1) i = c) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    rw [ha] at this
    exact Finset.mem_singleton.mp this

theorem F2 : ∀ z z' : Fin 4 → Bool, cnt z = 2 → cnt z' = 2 →
    (∀ i, z i = false → z' i = true) → P z = P z' := by
  decide

def A : Matrix (Fin 3) (Fin 4) ℝ := !![1, 0, 0, -1; 0, 1, 0, -1; 0, 0, 1, -1]

theorem A_ker (x x' : Fin 4 → ℝ) (h : A.mulVec x = A.mulVec x') :
    ∀ i, x i - x' i = x 3 - x' 3 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0 h1 h2
  intro i
  fin_cases i <;> simp <;> linarith

end OMA.X_mo_363869

open OMA.X_mo_363869 OMA.S_mo_363869 in
theorem OMA.solution : type_of% @OMA.S_mo_363869.main := by
  classical
  refine ⟨2, 4, 3, le_refl _, le_refl _, by norm_num, ⟨A, ?_⟩, ?_⟩
  · refine ⟨fun y => if (∃ x, ExactlySparse 2 x ∧ A.mulVec x = y ∧ P (zb x) = true)
      then c2 else c1, ?_⟩
    intro x hx c
    have hz := (sparse_iff x).mp hx
    have hdec : (if (∃ x', ExactlySparse 2 x' ∧ A.mulVec x' = A.mulVec x ∧ P (zb x') = true)
        then c2 else c1) = (if P (zb x) = true then c2 else c1) := by
      by_cases hp : P (zb x) = true
      · rw [if_pos ⟨x, hx, rfl, hp⟩, if_pos hp]
      · rw [if_neg hp, if_neg]
        rintro ⟨x', hx', heq, hp'⟩
        apply hp
        have hk := A_ker x x' heq.symm
        by_cases ht : x 3 - x' 3 = 0
        · have : x = x' := by
            funext i; have := hk i; linarith
          subst this; exact hp'
        · rw [F2 (zb x) (zb x') hz ((sparse_iff x').mp hx')]
          · exact hp'
          · intro i hi
            have hxi : x i = 0 := by simpa [zb] using hi
            have := hk i
            simp only [zb, decide_eq_true_eq]
            intro h'
            apply ht
            linarith
    simp only [hdec]
    obtain ⟨i, ⟨h1, h2⟩, h3⟩ := F1 (zb x) hz c
    refine ⟨i, ⟨by simpa [zb] using h1, h2⟩, fun j hj => h3 j ⟨by simpa [zb] using hj.1, hj.2⟩⟩
  · intro r hr B hinj
    let f := Matrix.mulVecLin B
    have hker : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp; omega)
    obtain ⟨z, hzk, hz0⟩ := (Submodule.ne_bot_iff _).mp hker
    obtain ⟨x, y, hx, hy, hxy⟩ := split z hz0
    have hB : B.mulVec x = B.mulVec y := by
      have : B.mulVec (x - y) = 0 := by rw [hxy]; exact hzk
      rw [Matrix.mulVec_sub] at this
      exact sub_eq_zero.mp this
    have := hinj hx hy hB
    apply hz0
    rw [← hxy, this, sub_self]
