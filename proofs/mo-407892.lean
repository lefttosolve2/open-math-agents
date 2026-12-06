import OMAStatements.S_mo_407892

open scoped InnerProductSpace

namespace OMA.P_mo_407892

noncomputable section

abbrev L2 : Type := lp (fun _ : ℕ => ℝ) 2

lemma w_mem : Memℓp (fun n : ℕ => (1:ℝ) / ((n:ℝ) + 1)) 2 := by
  apply memℓp_gen
  have h : Summable (fun n : ℕ => (1:ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
  refine h.congr (fun n => ?_)
  rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, abs_of_pos (by positivity),
    div_pow, one_pow]
  push_cast
  rfl

def w : L2 := ⟨_, w_mem⟩

lemma w_apply (n : ℕ) : w n = 1 / ((n:ℝ) + 1) := rfl

lemma w_ne : w ≠ 0 := by
  intro h
  have := congrArg (fun f : L2 => f 0) h
  simp [w_apply] at this

def c : ℝ := ‖w‖

lemma c_pos : 0 < c := norm_pos_iff.mpr w_ne

def x : L2 := lp.single 2 0 c

lemma x_norm : ‖x‖ = ‖w‖ := by
  rw [x, lp.norm_single (by norm_num), Real.norm_eq_abs, abs_of_pos c_pos, c]

def Rf : L2 ≃ₗᵢ[ℝ] L2 := Submodule.reflection (ℝ ∙ (x - w))ᗮ

lemma Rf_x : Rf x = w := Submodule.reflection_sub x_norm

def e : HilbertBasis ℕ ℝ L2 := ⟨LinearIsometryEquiv.refl ℝ L2⟩

def b : HilbertBasis ℕ ℝ L2 := ⟨Rf⟩

lemma inner_e (n : ℕ) : inner ℝ x (e n) = x n := by
  rw [real_inner_comm, ← HilbertBasis.repr_apply_apply]
  rfl

lemma inner_b (n : ℕ) : inner ℝ x (b n) = 1 / ((n:ℝ) + 1) := by
  rw [real_inner_comm, ← HilbertBasis.repr_apply_apply]
  show (Rf x) n = _
  rw [Rf_x, w_apply]

def α (n : ℕ) : ℝ := 1 / ((n:ℝ) + 1)

lemma α_pos (n : ℕ) : 0 < α n := by unfold α; positivity

lemma α_sq : Summable (fun n => α n ^ 2) := by
  have h : Summable (fun n : ℕ => (1:ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
  refine h.congr (fun n => ?_)
  unfold α
  rw [div_pow, one_pow]
  push_cast
  rfl

lemma x_ne (n : ℕ) (hn : n ≠ 0) : x n = 0 := by
  rw [x, lp.single_apply_ne _ _ _ hn]

lemma x_zero : x 0 = c := by
  rw [x, lp.single_apply_self]

lemma x_mem : x ∈ OMA.S_mo_407892.ellipsoid e α (c ^ 2 + 1) := by
  have hz : ∀ n, n ≠ 0 → (inner ℝ x (e n)) ^ 2 / (α n) ^ 2 = 0 := by
    intro n hn
    rw [inner_e, x_ne n hn]
    simp
  refine ⟨summable_of_ne_finset_zero (s := {0}) (fun n hn => hz n (by simpa using hn)), ?_⟩
  rw [tsum_eq_single 0 hz, inner_e, x_zero]
  simp [α]

lemma not_summable_w : ¬ Summable (fun n : ℕ => 1 / ((n:ℝ) + 1)) := by
  intro h
  apply Real.not_summable_one_div_natCast
  have h' : Summable (fun n : ℕ => (1:ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    refine h.congr (fun n => ?_)
    push_cast
    ring
  exact (summable_nat_add_iff 1).mp h'

end

end OMA.P_mo_407892

open OMA.P_mo_407892 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_407892.main) := by
  intro h
  obtain ⟨β, hβ, hβs, R, hR, hsub⟩ := h L2 e b α α_pos α_sq (c ^ 2 + 1) (by positivity)
  have hs := (hsub x_mem).1
  apply not_summable_w
  have hsum := (hs.add hβs).div_const 2
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hsum
  rw [inner_b]
  have hb := hβ n
  set t : ℝ := 1 / ((n:ℝ) + 1)
  have key : 0 ≤ (t / β n - β n) ^ 2 := sq_nonneg _
  have e1 : (t / β n - β n) ^ 2 = t ^ 2 / β n ^ 2 - 2 * t + β n ^ 2 := by
    field_simp
    ring
  linarith
