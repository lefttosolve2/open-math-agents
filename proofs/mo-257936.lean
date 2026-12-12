import OMAStatements.S_mo_257936

open OMA.S_mo_257936

open Topology Filter

namespace OMA.P_mo_257936

abbrev D := DihedralGroup 4

noncomputable def e (k : ZMod 4) : ℂ := Complex.I ^ k.val

lemma e_add (a b : ZMod 4) : e (a + b) = e a * e b := by
  unfold e
  rw [ZMod.val_add, ← pow_eq_pow_mod (a.val + b.val) Complex.I_pow_four, pow_add]

lemma e_zero : e 0 = 1 := by simp [e]

lemma e_pow4 (k : ZMod 4) : e k ^ 4 = 1 := by
  unfold e
  rw [← pow_mul, mul_comm, pow_mul, Complex.I_pow_four, one_pow]

lemma e_sq_neg (k : ZMod 4) : e (-k) ^ 2 = e k ^ 2 := by
  have h1 : e k * e (-k) = 1 := by rw [← e_add, add_neg_cancel, e_zero]
  have h4 := e_pow4 k
  calc e (-k) ^ 2 = e (-k) ^ 2 * e k ^ 4 := by rw [h4, mul_one]
    _ = e k ^ 2 * (e k * e (-k)) ^ 2 := by ring
    _ = e k ^ 2 := by rw [h1, one_pow, mul_one]

lemma e_one : e 1 = Complex.I := by
  unfold e
  rw [show (1 : ZMod 4).val = 1 from rfl, pow_one]

lemma e_neg_one : e (-1) = -Complex.I := by
  unfold e
  rw [show (-1 : ZMod 4).val = 3 by decide, pow_succ, Complex.I_sq, neg_one_mul]

noncomputable def act : D → V → V
  | .r k, p => (e k * p.1, e (-k) * p.2)
  | .sr k, p => (e (-k) * p.2, e k * p.1)

lemma act_one (p : V) : act 1 p = p := by
  rw [DihedralGroup.one_def]
  simp [act, e_zero]

lemma act_mul (g h : D) (p : V) : act (g * h) p = act g (act h p) := by
  rcases g with i | i <;> rcases h with j | j <;>
    simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
      DihedralGroup.sr_mul_sr, act, neg_sub, sub_eq_add_neg, neg_add_rev, neg_neg, e_add,
      Prod.mk.injEq] <;>
    constructor <;> ring

lemma act_add (g : D) (p q : V) : act g (p + q) = act g p + act g q := by
  rcases g with i | i <;>
    simp only [act, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Prod.mk.injEq] <;>
    constructor <;> ring

lemma act_smul (g : D) (c : ℂ) (p : V) : act g (c • p) = c • act g p := by
  rcases g with i | i <;>
    simp only [act, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] <;>
    constructor <;> ring

noncomputable def L (g : D) : V ≃ₗ[ℂ] V where
  toFun := act g
  map_add' := act_add g
  map_smul' := act_smul g
  invFun := act g⁻¹
  left_inv := fun p => by rw [← act_mul, inv_mul_cancel, act_one]
  right_inv := fun p => by rw [← act_mul, mul_inv_cancel, act_one]

noncomputable def ρ : D →* (V ≃ₗ[ℂ] V) where
  toFun := L
  map_one' := LinearEquiv.ext act_one
  map_mul' := fun g h => LinearEquiv.ext (act_mul g h)

noncomputable def R : Subgroup D where
  carrier := {g | act g (1, 1) = (1, 1)}
  mul_mem' := by
    intro a b ha hb
    change act a (1, 1) = (1, 1) at ha
    change act b (1, 1) = (1, 1) at hb
    change act (a * b) (1, 1) = (1, 1)
    rw [act_mul, hb, ha]
  one_mem' := act_one _
  inv_mem' := by
    intro g hg
    change act g (1, 1) = (1, 1) at hg
    change act g⁻¹ (1, 1) = (1, 1)
    have h := act_mul g⁻¹ g (1, 1)
    rw [inv_mul_cancel, act_one, hg] at h
    exact h.symm

lemma sr0_mem : DihedralGroup.sr 0 ∈ R := by
  change act (DihedralGroup.sr 0) (1, 1) = (1, 1)
  simp [act, e_zero]

lemma sat_sq (q : V) (hq : q ∈ sat ρ R) : q.1 ^ 2 = q.2 ^ 2 := by
  obtain ⟨g, x, hx, rfl⟩ := hq
  have hx2 := hx _ sr0_mem
  change act (DihedralGroup.sr 0) x = x at hx2
  have h12 : x.2 = x.1 := by
    have := congrArg Prod.fst hx2
    simpa [act, e_zero] using this
  change (act g x).1 ^ 2 = (act g x).2 ^ 2
  rcases g with k | k <;> simp only [act, h12, mul_pow, e_sq_neg]

lemma fix_diag (z : ℂ) : ∀ r ∈ R, ρ r (z • ((1 : ℂ), (1 : ℂ))) = z • ((1 : ℂ), (1 : ℂ)) := by
  intro r hr
  change act r (z • ((1 : ℂ), (1 : ℂ))) = _
  rw [act_smul, show act r (1, 1) = (1, 1) from hr]

lemma mem_u (z : ℂ) : z • ((1 : ℂ), (1 : ℂ)) ∈ sat ρ R := by
  refine ⟨1, z • ((1 : ℂ), (1 : ℂ)), fix_diag z, ?_⟩
  rw [map_one]
  rfl

lemma mem_v (z : ℂ) : z • ((1 : ℂ), (-1 : ℂ)) ∈ sat ρ R := by
  refine ⟨DihedralGroup.r 1, (-Complex.I * z) • ((1 : ℂ), (1 : ℂ)), fix_diag _, ?_⟩
  change act (DihedralGroup.r 1) ((-Complex.I * z) • ((1 : ℂ), (1 : ℂ))) = _
  rw [act_smul]
  simp only [act, e_one, e_neg_one, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  constructor
  · linear_combination (-z) * Complex.I_sq
  · linear_combination z * Complex.I_sq

lemma vel (w : V) (hw : ∀ z : ℂ, z • w ∈ sat ρ R) : velocity (sat ρ R) 0 w := by
  refine ⟨fun t => (t : ℂ) • w, by simp, ?_, Filter.Eventually.of_forall (fun t => hw _)⟩
  have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp).smul_const w
  simpa using this

lemma free : ∃ f : MvPolynomial (Fin 2) ℂ, f ≠ 0 ∧ ∀ x : V,
    MvPolynomial.eval (![x.1, x.2]) f ≠ 0 → ∀ g : D, ρ g x = x → g = 1 := by
  refine ⟨MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 0 ^ 4 - MvPolynomial.X 1 ^ 4),
    ?_, ?_⟩
  · intro h
    have := congrArg (MvPolynomial.eval ![(1 : ℂ), 2]) h
    norm_num at this
  · intro x hx g hg
    have h1 : x.1 ≠ 0 := fun h => hx (by simp [h])
    have h3 : x.1 ^ 4 ≠ x.2 ^ 4 := fun h => hx (by simp [h])
    change act g x = x at hg
    rcases g with k | k
    · have hk := congrArg Prod.fst hg
      simp only [act] at hk
      have hek : e k = 1 := mul_right_cancel₀ h1 (hk.trans (one_mul x.1).symm)
      unfold e at hek
      obtain ⟨m, hm⟩ : ∃ m, m = k.val := ⟨_, rfl⟩
      have hlt : m < 4 := hm ▸ ZMod.val_lt k
      rw [← hm] at hek
      interval_cases m
      · have hk0 : k = 0 := (ZMod.val_eq_zero k).mp hm.symm
        rw [hk0, DihedralGroup.one_def]
      all_goals norm_num [pow_succ, Complex.ext_iff] at hek
    · have ha := congrArg Prod.fst hg
      simp only [act] at ha
      exact absurd (by rw [← ha, mul_pow, e_pow4, one_mul]) h3

lemma not_main : ¬ (type_of% @OMA.S_mo_257936.main) := by
  intro H
  have hp : (0 : V) ∈ sat ρ R := ⟨1, 0, fun r _ => map_zero _, map_zero _⟩
  obtain ⟨c, _, hc, hev⟩ := H D ρ free R 0 hp ((1 : ℂ), (1 : ℂ)) ((1 : ℂ), (-1 : ℂ))
    (vel _ mem_u) (vel _ mem_v)
  have hfst := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
  have hsnd := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
  have hd : HasDerivAt (fun t => (c t).1 - (c t).2) 2 0 :=
    (hfst.sub hsnd).congr_deriv (by norm_num)
  have hs : HasDerivAt (fun t => (c t).1 + (c t).2) 2 0 :=
    (hfst.add hsnd).congr_deriv (by norm_num)
  have e1 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (c t).1 - (c t).2 ≠ 0 := hd.eventually_ne (by norm_num)
  have e2 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (c t).1 + (c t).2 ≠ 0 := hs.eventually_ne (by norm_num)
  have e3 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), c t ∈ sat ρ R := hev.filter_mono nhdsWithin_le_nhds
  obtain ⟨t, h1, h2, h3⟩ := (e1.and (e2.and e3)).exists
  have h4 := sat_sq _ h3
  exact mul_ne_zero h1 h2 (by linear_combination h4)

end OMA.P_mo_257936

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_257936.main) := OMA.P_mo_257936.not_main
