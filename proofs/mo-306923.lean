import OMAStatements.S_mo_306923
import Mathlib
-- Credit: @pankajarm

open Set Topology unitInterval

noncomputable section

namespace OMA.S_mo_306923
namespace X182

lemma radialCoord_zero (x : I) : radialCoord 0 x = x := by
  apply Subtype.ext; simp [radialCoord]

lemma radialCoord_one (x : I) : radialCoord 1 x = midpoint := by
  apply Subtype.ext; simp [radialCoord, midpoint]

lemma radial_zero (n : ℕ) (z : Cylinder n) : radial n 0 z = z := by
  simp [radial, radialCoord_zero]

lemma radial_one (n : ℕ) (z : Cylinder n) : radial n 1 z = center n := by
  simp [radial, radialCoord_one, center]

lemma continuous_radialCoord : Continuous (fun q : I × I => radialCoord q.1 q.2) := by
  unfold radialCoord
  apply Continuous.subtype_mk
  fun_prop

lemma continuous_radial (n : ℕ) : Continuous (fun q : I × Cylinder n => radial n q.1 q.2) := by
  unfold radial
  refine Continuous.prodMk ?_ (continuous_pi fun i => ?_)
  · exact continuous_radialCoord.comp (continuous_fst.prodMk continuous_snd.fst)
  · exact continuous_radialCoord.comp
      (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd.snd))

lemma isClosed_rim (n : ℕ) : IsClosed (rim n) := by
  have : rim n = ⋃ i, ({x : Cube n | x i = 0} ∪ {x | x i = 1}) := by
    ext x; simp [rim]
  rw [this]
  exact isClosed_iUnion_of_finite fun i =>
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply i) continuous_const)

lemma isClosed_horn (n : ℕ) : IsClosed (horn n) := by
  have : horn n = {z : Cylinder n | z.1 = 0} ∪ Prod.snd ⁻¹' rim n := by
    ext z; simp [horn]
  rw [this]
  exact (isClosed_eq continuous_fst continuous_const).union
    ((isClosed_rim n).preimage continuous_snd)

lemma continuous_if_closed {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {P : X → Prop} [DecidablePred P] {B : Set X} (hA : IsClosed {x | P x}) (hB : IsClosed B)
    (hcov : ∀ x, ¬ P x → x ∈ B) {f g : X → Y} (hf : ContinuousOn f {x | P x})
    (hg : ContinuousOn g B) (hfg : ∀ x, P x → x ∈ B → f x = g x) :
    Continuous (fun x => if P x then f x else g x) := by
  have hsub : closure {x | ¬ P x} ⊆ B := closure_minimal (fun x hx => hcov x hx) hB
  apply continuous_if
  · intro a ha
    rw [frontier_eq_closure_inter_closure] at ha
    apply hfg
    · have := ha.1
      rwa [hA.closure_eq] at this
    · exact hsub ha.2
  · rw [hA.closure_eq]; exact hf
  · exact hg.mono hsub

/-! Retraction of the cylinder onto the horn (projection from the point (2, center)). -/

def cdev (n : ℕ) (w : Cylinder n) : Fin n → ℝ := fun i => (w.2 i : ℝ) - 1 / 2

lemma continuous_cdev (n : ℕ) : Continuous (cdev n) := by
  unfold cdev; fun_prop

lemma abs_cdev_le (n : ℕ) (w : Cylinder n) (i : Fin n) : |cdev n w i| ≤ 1 / 2 := by
  unfold cdev
  rw [abs_le]; constructor <;> linarith [(w.2 i).2.1, (w.2 i).2.2]

lemma norm_cdev_le (n : ℕ) (w : Cylinder n) : ‖cdev n w‖ ≤ 1 / 2 :=
  (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => by
    rw [Real.norm_eq_abs]; exact abs_cdev_le n w i

def rD (n : ℕ) (w : Cylinder n) : ℝ := max (2 - (w.1 : ℝ)) (4 * ‖cdev n w‖)

lemma continuous_rD (n : ℕ) : Continuous (rD n) := by
  unfold rD
  exact (by fun_prop : Continuous fun w : Cylinder n => 2 - (w.1 : ℝ)).max
    (continuous_const.mul (continuous_cdev n).norm)

lemma rD_ge (n : ℕ) (w : Cylinder n) : 2 - (w.1 : ℝ) ≤ rD n w := le_max_left _ _

lemma rD_ge' (n : ℕ) (w : Cylinder n) : 4 * ‖cdev n w‖ ≤ rD n w := le_max_right _ _

lemma rD_pos (n : ℕ) (w : Cylinder n) : 1 ≤ rD n w := by
  linarith [rD_ge n w, w.1.2.2]

lemma rD_le (n : ℕ) (w : Cylinder n) : rD n w ≤ 2 * (2 - (w.1 : ℝ)) := by
  unfold rD
  apply max_le
  · linarith [w.1.2.2]
  · linarith [norm_cdev_le n w, w.1.2.2]

def rT (n : ℕ) (w : Cylinder n) : I :=
  ⟨2 - 2 * (2 - (w.1 : ℝ)) / rD n w, by
    have hD := rD_pos n w
    constructor
    · have : 2 * (2 - (w.1 : ℝ)) / rD n w ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [rD_ge n w]
      linarith
    · have : 1 ≤ 2 * (2 - (w.1 : ℝ)) / rD n w := by
        rw [le_div_iff₀ (by linarith)]; linarith [rD_le n w]
      linarith⟩

def rX (n : ℕ) (w : Cylinder n) (i : Fin n) : I :=
  ⟨1 / 2 + 2 * cdev n w i / rD n w, by
    have hD := rD_pos n w
    have h1 : |2 * cdev n w i / rD n w| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (by linarith : (0:ℝ) < rD n w), div_le_iff₀ (by linarith),
        abs_mul]
      have := (abs_cdev_le n w i).trans' (le_refl _)
      have h2 : |cdev n w i| ≤ ‖cdev n w‖ := by
        rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (cdev n w) i
      have := rD_ge' n w
      norm_num; linarith
    rw [abs_le] at h1
    constructor <;> linarith [h1.1, h1.2]⟩

lemma rD_eq_two (n : ℕ) (w : Cylinder n) (hw : w ∈ horn n) : rD n w = 2 := by
  rcases hw with h | ⟨i, hi⟩
  · unfold rD; rw [h]; simp only [Set.Icc.coe_zero, sub_zero]
    apply max_eq_left; linarith [norm_cdev_le n w]
  · have h2 : |cdev n w i| ≤ ‖cdev n w‖ := by
      rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (cdev n w) i
    have h3 : |cdev n w i| = 1 / 2 := by
      unfold cdev; rcases hi with hi | hi <;> rw [hi] <;> norm_num
    have hm : ‖cdev n w‖ = 1 / 2 := le_antisymm (norm_cdev_le n w) (h3 ▸ h2)
    unfold rD; rw [hm, max_eq_right] <;> norm_num
    exact w.1.2.1


lemma rmem (n : ℕ) (w : Cylinder n) : (rT n w, fun i => rX n w i) ∈ horn n := by
  by_cases h : 4 * ‖cdev n w‖ ≤ 2 - (w.1 : ℝ)
  · left
    have hD : rD n w = 2 - (w.1 : ℝ) := max_eq_left h
    apply Subtype.ext
    simp only [rT, hD, Set.Icc.coe_zero]
    have : (2 - (w.1 : ℝ)) ≠ 0 := by linarith [w.1.2.2]
    field_simp; ring
  · right
    push Not at h
    have hD : rD n w = 4 * ‖cdev n w‖ := max_eq_right h.le
    have hm : 0 < ‖cdev n w‖ := by linarith [w.1.2.2]
    obtain ⟨i, hi⟩ : ∃ i, |cdev n w i| = ‖cdev n w‖ := by
      by_contra hc
      push Not at hc
      have : ‖cdev n w‖ < ‖cdev n w‖ := (pi_norm_lt_iff hm).mpr fun i => by
        rw [Real.norm_eq_abs]
        exact lt_of_le_of_ne (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (cdev n w) i)
          (hc i)
      exact lt_irrefl _ this
    refine ⟨i, ?_⟩
    rcases abs_eq hm.le |>.mp hi with h1 | h1
    · right; apply Subtype.ext
      simp only [rX, hD, h1, Set.Icc.coe_one]
      field_simp; ring
    · left; apply Subtype.ext
      simp only [rX, hD, h1, Set.Icc.coe_zero]
      field_simp; ring

lemma continuous_rT (n : ℕ) : Continuous (rT n) := by
  unfold rT
  apply Continuous.subtype_mk
  refine continuous_const.sub (Continuous.div (by fun_prop) (continuous_rD n) ?_)
  intro w; linarith [rD_pos n w]

lemma continuous_rX (n : ℕ) (i : Fin n) : Continuous (fun w => rX n w i) := by
  unfold rX
  apply Continuous.subtype_mk
  refine continuous_const.add (Continuous.div ?_ (continuous_rD n) ?_)
  · exact continuous_const.mul ((continuous_apply i).comp (continuous_cdev n))
  · intro w; linarith [rD_pos n w]

def retr (n : ℕ) : C(Cylinder n, horn n) :=
  ⟨fun w => ⟨(rT n w, fun i => rX n w i), rmem n w⟩,
    ((continuous_rT n).prodMk (continuous_pi fun i => continuous_rX n i)).subtype_mk _⟩

lemma retr_horn (n : ℕ) (w : Cylinder n) (hw : w ∈ horn n) : (retr n w).1 = w := by
  have hD := rD_eq_two n w hw
  show (rT n w, fun i => rX n w i) = w
  refine Prod.ext ?_ (funext fun i => ?_)
  · apply Subtype.ext; simp only [rT, hD]; ring
  · apply Subtype.ext; simp only [rX, hD, cdev]; ring

lemma retr_horn' (n : ℕ) (z : horn n) : retr n z.1 = z :=
  Subtype.ext (retr_horn n z.1 z.2)

/-! Contraction of the horn to its corner. -/

def proj (x : ℝ) : I := Set.projIcc 0 1 zero_le_one x

lemma continuous_proj : Continuous proj :=
  (continuous_projIcc : Continuous (Set.projIcc (0:ℝ) 1 zero_le_one))

lemma proj_of_ge (x : ℝ) (h : 1 ≤ x) : (proj x : ℝ) = 1 := by
  simp [proj, Set.projIcc_of_right_le _ h]

lemma proj_of_le (x : ℝ) (h : x ≤ 0) : (proj x : ℝ) = 0 := by
  simp [proj, Set.projIcc_of_le_left _ h]

lemma proj_of_mem (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : (proj x : ℝ) = x := by
  simp [proj, Set.projIcc_of_mem _ ⟨h0, h1⟩]

def hcon (n : ℕ) (a : I) (z : horn n) : horn n :=
  ⟨(⟨(z.1.1 : ℝ) * (proj (1 - 2 * a) : ℝ), mul_nonneg z.1.1.2.1 (proj _).2.1,
      mul_le_one₀ z.1.1.2.2 (proj _).2.1 (proj _).2.2⟩,
    fun i => ⟨(z.1.2 i : ℝ) * (proj (2 - 2 * a) : ℝ), mul_nonneg (z.1.2 i).2.1 (proj _).2.1,
      mul_le_one₀ (z.1.2 i).2.2 (proj _).2.1 (proj _).2.2⟩), by
    by_cases ha : (a : ℝ) ≤ 1 / 2
    · have h1 : (proj (2 - 2 * a) : ℝ) = 1 := proj_of_ge _ (by linarith)
      rcases z.2 with h | ⟨i, hi⟩
      · left; apply Subtype.ext; simp [h]
      · right; refine ⟨i, ?_⟩
        rcases hi with hi | hi
        · left; apply Subtype.ext; simp [h1, hi]
        · right; apply Subtype.ext; simp [h1, hi]
    · have h1 : (proj (1 - 2 * a) : ℝ) = 0 := proj_of_le _ (by linarith)
      left; apply Subtype.ext; simp [h1]⟩

lemma continuous_hcon (n : ℕ) : Continuous (fun q : I × horn n => hcon n q.1 q.2) := by
  unfold hcon
  apply Continuous.subtype_mk
  refine Continuous.prodMk ?_ (continuous_pi fun i => ?_)
  · apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp
      continuous_snd))).mul (continuous_subtype_val.comp (continuous_proj.comp (by fun_prop)))
  · apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp ((continuous_apply i).comp (continuous_snd.comp
      (continuous_subtype_val.comp continuous_snd)))).mul
      (continuous_subtype_val.comp (continuous_proj.comp (by fun_prop)))

lemma hcon_zero (n : ℕ) (z : horn n) : hcon n 0 z = z := by
  have h1 : (proj (1 - 2 * ((0 : I) : ℝ)) : ℝ) = 1 := proj_of_ge _ (by simp)
  have h2 : (proj (2 - 2 * ((0 : I) : ℝ)) : ℝ) = 1 := proj_of_ge _ (by simp)
  apply Subtype.ext
  refine Prod.ext ?_ (funext fun i => ?_)
  · apply Subtype.ext; simp only [hcon]; rw [h1, mul_one]
  · apply Subtype.ext; simp only [hcon]; rw [h2, mul_one]

lemma hcon_one (n : ℕ) (z : horn n) : hcon n 1 z = hornCorner n := by
  have h1 : (proj (1 - 2 * ((1 : I) : ℝ)) : ℝ) = 0 := proj_of_le _ (by norm_num)
  have h2 : (proj (2 - 2 * ((1 : I) : ℝ)) : ℝ) = 0 := proj_of_le _ (by norm_num)
  apply Subtype.ext
  refine Prod.ext ?_ (funext fun i => ?_)
  · apply Subtype.ext; simp only [hcon]; rw [h1, mul_zero]; rfl
  · apply Subtype.ext; simp only [hcon]; rw [h2, mul_zero]; rfl

lemma horn_homotopic {Y : Type*} [TopologicalSpace Y] (n : ℕ) (a b : C(horn n, Y))
    (hab : Joined (a (hornCorner n)) (b (hornCorner n))) : a.Homotopic b := by
  have key : ∀ c : C(horn n, Y), c.Homotopic (ContinuousMap.const _ (c (hornCorner n))) := by
    intro c
    refine ⟨{ toFun := fun q => c (hcon n q.1 q.2)
              continuous_toFun := c.continuous.comp (continuous_hcon n)
              map_zero_left := fun z => by simp [hcon_zero]
              map_one_left := fun z => by simp [hcon_one] }⟩
  obtain ⟨γ⟩ := hab
  have hc : (ContinuousMap.const (horn n) (a (hornCorner n))).Homotopic
      (ContinuousMap.const (horn n) (b (hornCorner n))) :=
    ⟨{ toFun := fun q => γ q.1
       continuous_toFun := γ.continuous.comp continuous_fst
       map_zero_left := fun z => by simp
       map_one_left := fun z => by simp }⟩
  exact ((key a).trans hc).trans (key b).symm

/-! The auxiliary cube used to fill a three-sided square times the cylinder. -/

def psi (u : I) : I := proj (2 * (u : ℝ) - 1 / 2)

def psiInv (u : I) : I := ⟨((u : ℝ) + 1 / 2) / 2, by
  constructor <;> linarith [u.2.1, u.2.2]⟩

lemma psi_psiInv (u : I) : psi (psiInv u) = u := by
  apply Subtype.ext
  simp only [psi, psiInv]
  rw [proj_of_mem _ (by linarith [u.2.1]) (by linarith [u.2.2])]
  ring

lemma continuous_psi : Continuous psi := continuous_proj.comp (by fun_prop)

lemma continuous_psiInv : Continuous psiInv := by
  unfold psiInv; apply Continuous.subtype_mk; fun_prop

def hcut (u : I) : ℝ := min 1 (min (4 * (u : ℝ)) (4 - 4 * (u : ℝ)))

lemma continuous_hcut : Continuous hcut := by
  unfold hcut
  exact continuous_const.min ((continuous_const.mul continuous_subtype_val).min
    (continuous_const.sub (continuous_const.mul continuous_subtype_val)))

lemma hcut_nonneg (u : I) : 0 ≤ hcut u := by
  unfold hcut
  exact le_min (by norm_num) (le_min (by linarith [u.2.1]) (by linarith [u.2.2]))

lemma hcut_le_one (u : I) : hcut u ≤ 1 := min_le_left _ _

lemma hcut_eq_zero (u : I) (h : u = 0 ∨ u = 1) : hcut u = 0 := by
  unfold hcut
  rcases h with h | h <;> rw [h] <;> norm_num

lemma hcut_psiInv (u : I) : hcut (psiInv u) = 1 := by
  unfold hcut psiInv
  simp only
  apply min_eq_left
  exact le_min (by linarith [u.2.1]) (by linarith [u.2.2])

def rho (n : ℕ) (y : Cylinder (n + 2)) : ℝ := ∏ j : Fin (n + 1), hcut (y.2 j.succ)

lemma continuous_rho (n : ℕ) : Continuous (rho n) := by
  unfold rho
  exact continuous_finsetProd _ fun j _ =>
    continuous_hcut.comp ((continuous_apply j.succ).comp continuous_snd)

lemma rho_nonneg (n : ℕ) (y : Cylinder (n + 2)) : 0 ≤ rho n y :=
  Finset.prod_nonneg fun j _ => hcut_nonneg _

lemma rho_le_one (n : ℕ) (y : Cylinder (n + 2)) : rho n y ≤ 1 :=
  Finset.prod_le_one (fun j _ => hcut_nonneg _) fun j _ => hcut_le_one _

def vA (n : ℕ) (y : Cylinder (n + 2)) : ℝ := (y.1 : ℝ) * rho n y

def tauA (n : ℕ) (y : Cylinder (n + 2)) : ℝ := (y.2 0 : ℝ) * (1 + vA n y)

lemma continuous_tauA (n : ℕ) : Continuous (tauA n) := by
  unfold tauA vA
  exact (continuous_subtype_val.comp ((continuous_apply 0).comp continuous_snd)).mul
    (continuous_const.add ((continuous_subtype_val.comp continuous_fst).mul (continuous_rho n)))

def wA (n : ℕ) (y : Cylinder (n + 2)) : Cylinder n :=
  (psi (y.2 (0 : Fin (n + 1)).succ), fun j => psi (y.2 j.succ.succ))

lemma continuous_wA (n : ℕ) : Continuous (wA n) := by
  unfold wA
  exact (continuous_psi.comp ((continuous_apply ((0 : Fin (n + 1)).succ)).comp
    continuous_snd)).prodMk (continuous_pi fun j => continuous_psi.comp
      ((continuous_apply j.succ.succ).comp continuous_snd))

def sigA (n : ℕ) (t : I) (w : Cylinder n) : Cylinder (n + 2) :=
  (1, Fin.cons t (Fin.cons (psiInv w.1) (fun j => psiInv (w.2 j))))

lemma sigA_zero (n : ℕ) (t : I) (w : Cylinder n) : (sigA n t w).2 0 = t := by
  simp [sigA]

lemma continuous_sigA (n : ℕ) : Continuous (fun q : I × Cylinder n => sigA n q.1 q.2) := by
  unfold sigA
  refine continuous_const.prodMk (continuous_pi fun i => ?_)
  induction i using Fin.cases with
  | zero => simpa using continuous_fst
  | succ i =>
    induction i using Fin.cases with
    | zero =>
      simp only [Fin.cons_succ]
      exact continuous_psiInv.comp continuous_snd.fst
    | succ j =>
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact continuous_psiInv.comp ((continuous_apply j).comp continuous_snd.snd)

lemma wA_sigA (n : ℕ) (t : I) (w : Cylinder n) : wA n (sigA n t w) = w := by
  simp [wA, sigA, psi_psiInv]

lemma rho_sigA (n : ℕ) (t : I) (w : Cylinder n) : rho n (sigA n t w) = 1 := by
  unfold rho
  apply Finset.prod_eq_one
  intro j _
  induction j using Fin.cases with
  | zero => simp [sigA, hcut_psiInv]
  | succ j => simp [sigA, hcut_psiInv]

lemma tauA_sigA (n : ℕ) (t : I) (w : Cylinder n) : tauA n (sigA n t w) = (t : ℝ) * 2 := by
  unfold tauA vA
  rw [rho_sigA, sigA_zero]
  simp [sigA]; norm_num

lemma sigA_mem (n : ℕ) (t : I) (w : Cylinder n) (ht : t = 0 ∨ t = 1) :
    sigA n t w ∈ horn (n + 2) :=
  Or.inr ⟨0, by rw [sigA_zero]; exact ht⟩

lemma proj_tauA (n : ℕ) (y : Cylinder (n + 2)) (hy : y ∈ horn (n + 2)) :
    proj (tauA n y) = y.2 0 := by
  have hv0 : 0 ≤ vA n y := mul_nonneg y.1.2.1 (rho_nonneg n y)
  have key : vA n y = 0 → proj (tauA n y) = y.2 0 := by
    intro hv
    apply Subtype.ext
    unfold tauA; rw [hv, add_zero, mul_one]
    exact proj_of_mem _ (y.2 0).2.1 (y.2 0).2.2
  rcases hy with h | ⟨i, hi⟩
  · apply key; unfold vA; rw [h]; simp
  · induction i using Fin.cases with
    | zero =>
      rcases hi with h | h
      · apply Subtype.ext; unfold tauA; rw [h]; simp [proj_of_le]
      · apply Subtype.ext; unfold tauA; rw [h]
        simp only [Set.Icc.coe_one, one_mul]
        exact proj_of_ge _ (by linarith)
    | succ j =>
      apply key; unfold vA rho
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (hcut_eq_zero _ hi), mul_zero]

section lifting

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : C(E, X)} {n : ℕ}
  {φ : C(Cylinder n, X)} {s : C(horn n, E)}

def Mfun (L : HornLift p φ s) (H : C(I × horn n, E)) (τ : ℝ) (z : horn n) : E :=
  if τ ≤ 1 then L.lift (proj τ, z) else H (proj (τ - 1), z)

lemma proj_zero' : proj 0 = 0 := Subtype.ext (proj_of_mem 0 le_rfl zero_le_one)

lemma proj_one' : proj 1 = 1 := Subtype.ext (proj_of_mem 1 zero_le_one le_rfl)

lemma continuous_Mfun (L : HornLift p φ s) (H : C(I × horn n, E))
    (hH0 : ∀ z, H (0, z) = L.lift (1, z)) :
    Continuous (fun q : ℝ × horn n => Mfun L H q.1 q.2) := by
  unfold Mfun
  refine Continuous.if_le ?_ ?_ continuous_fst continuous_const ?_
  · exact L.lift.continuous.comp ((continuous_proj.comp continuous_fst).prodMk continuous_snd)
  · exact H.continuous.comp
      ((continuous_proj.comp (continuous_fst.sub continuous_const)).prodMk continuous_snd)
  · intro q hq
    rw [hq, sub_self, proj_zero', proj_one', hH0]

lemma p_Mfun (L : HornLift p φ s) (H : C(I × horn n, E))
    (hHp : ∀ v z, p (H (v, z)) = φ (center n)) (τ : ℝ) (z : horn n) :
    p (Mfun L H τ z) = φ (radial n (proj τ) z.1) := by
  unfold Mfun
  split_ifs with h
  · exact L.projects _ _
  · rw [hHp]
    have : proj τ = 1 := Subtype.ext (proj_of_ge _ (by linarith))
    rw [this, radial_one]

lemma Mfun_zero (L : HornLift p φ s) (H : C(I × horn n, E)) (z : horn n) :
    Mfun L H 0 z = s z := by
  unfold Mfun
  rw [if_pos zero_le_one, proj_zero', L.initial]

lemma Mfun_two (L : HornLift p φ s) (H : C(I × horn n, E)) (z : horn n) :
    Mfun L H 2 z = H (1, z) := by
  unfold Mfun
  rw [if_neg (by norm_num)]
  norm_num [proj_one']

end lifting

lemma symm_eq_zero' {t : I} (h : unitInterval.symm t = 0) : t = 1 := by
  have := congrArg unitInterval.symm h
  rwa [unitInterval.symm_symm, unitInterval.symm_zero] at this

theorem backward {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (p : C(E, X)) (hS : Serre p) (n : ℕ) (φ : C(Cylinder n, X)) (s : C(horn n, E))
    (f : C(boundary n, Fiber p (φ (center n)))) (L : HornLift p φ s)
    (h : p (L.lift (1, hornCorner n)) = φ (center n))
    (hj : Joined (f (boundaryCorner n)) ⟨L.lift (1, hornCorner n), h⟩) :
    Prescribes p φ s f := by
  classical
  let L1 : C(horn n, Fiber p (φ (center n))) :=
    ⟨fun z => ⟨L.lift (1, z), (L.projects 1 z).trans (congrArg φ (radial_one n z.1))⟩,
      (L.lift.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  have hhom : L1.Homotopic (f.comp (hornInclusion n)) :=
    horn_homotopic n L1 (f.comp (hornInclusion n)) (by exact hj.symm)
  obtain ⟨HH⟩ := hhom
  let H : C(I × horn n, E) := ⟨fun q => (HH q).1, continuous_subtype_val.comp HH.continuous⟩
  have hH0 : ∀ z, H (0, z) = L.lift (1, z) := fun z => by
    simp only [H, ContinuousMap.coe_mk, ContinuousMap.Homotopy.apply_zero]; rfl
  have hH1 : ∀ z, H (1, z) = (f (hornInclusion n z)).1 := fun z => by
    simp only [H, ContinuousMap.coe_mk, ContinuousMap.Homotopy.apply_one]; rfl
  have hHp : ∀ v z, p (H (v, z)) = φ (center n) := fun v z => (HH (v, z)).2
  -- Stage A: fill the three-sided square times the horn.
  let baseA : C(Cylinder (n + 2), X) :=
    ⟨fun y => φ (radial n (y.2 0) (retr n (wA n y)).1),
      φ.continuous.comp ((continuous_radial n).comp
        (((continuous_apply 0).comp continuous_snd).prodMk
          (continuous_subtype_val.comp ((retr n).continuous.comp (continuous_wA n)))))⟩
  let dataA : C(horn (n + 2), E) :=
    ⟨fun y => Mfun L H (tauA n y.1) (retr n (wA n y.1)),
      (continuous_Mfun L H hH0).comp (((continuous_tauA n).comp continuous_subtype_val).prodMk
        ((retr n).continuous.comp ((continuous_wA n).comp continuous_subtype_val)))⟩
  have hdA : ∀ y : horn (n + 2), p (dataA y) = baseA y.1 := by
    intro y
    simp only [dataA, baseA, ContinuousMap.coe_mk]
    rw [p_Mfun L H hHp, proj_tauA n y.1 y.2]
  obtain ⟨FA, hFAp, hFAh⟩ := hS.1 (n + 2) baseA dataA hdA
  have A1 : ∀ (t : I) (z : horn n), p (FA (sigA n t z.1)) = φ (radial n t z.1) := by
    intro t z
    rw [hFAp]; simp only [baseA, ContinuousMap.coe_mk]
    rw [sigA_zero, wA_sigA, retr_horn n z.1 z.2]
  have A0 : ∀ z : horn n, FA (sigA n 0 z.1) = s z := by
    intro z
    refine (hFAh ⟨sigA n 0 z.1, sigA_mem n 0 z.1 (Or.inl rfl)⟩).trans ?_
    simp only [dataA, ContinuousMap.coe_mk]
    rw [tauA_sigA, wA_sigA, retr_horn']
    simp only [Set.Icc.coe_zero, zero_mul]
    exact Mfun_zero L H z
  have A2 : ∀ z : horn n, FA (sigA n 1 z.1) = (f (hornInclusion n z)).1 := by
    intro z
    refine (hFAh ⟨sigA n 1 z.1, sigA_mem n 1 z.1 (Or.inr rfl)⟩).trans ?_
    simp only [dataA, ContinuousMap.coe_mk]
    rw [tauA_sigA, wA_sigA, retr_horn']
    simp only [Set.Icc.coe_one, one_mul]
    rw [Mfun_two, hH1]
  -- Stage B: fill the top face.
  have topmem : ∀ x : Cube n, ((1 : I), x) ∈ boundary n := fun x => Or.inr rfl
  have rimmem : ∀ x : Cube n, x ∈ rim n → ((1 : I), x) ∈ horn n := fun x hx => Or.inr hx
  let baseB : C(Cylinder n, X) :=
    ⟨fun y => φ (radial n (unitInterval.symm y.1) ((1 : I), y.2)),
      φ.continuous.comp ((continuous_radial n).comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk
          (continuous_const.prodMk continuous_snd)))⟩
  have hcontB : Continuous (fun y : horn n => if y.1.1 = 0 then (f ⟨((1 : I), y.1.2), topmem _⟩).1
      else FA (sigA n (unitInterval.symm y.1.1) ((1 : I), y.1.2))) := by
    refine continuous_if_closed (B := {y : horn n | y.1.2 ∈ rim n})
      (isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const)
      ((isClosed_rim n).preimage (continuous_snd.comp continuous_subtype_val))
      (fun y hy => y.2.resolve_left hy) ?_ ?_ ?_
    · exact Continuous.continuousOn (continuous_subtype_val.comp (f.continuous.comp
        ((continuous_const.prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _)))
    · exact Continuous.continuousOn (FA.continuous.comp ((continuous_sigA n).comp
        ((unitInterval.continuous_symm.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_const.prodMk (continuous_snd.comp continuous_subtype_val)))))
    · intro y h0 hx
      have h0' : y.1.1 = 0 := h0
      simp only [h0', unitInterval.symm_zero]
      exact (A2 ⟨((1 : I), y.1.2), rimmem _ hx⟩).symm
  let dataB : C(horn n, E) := ⟨_, hcontB⟩
  have hdB : ∀ y : horn n, p (dataB y) = baseB y.1 := by
    intro y
    simp only [dataB, baseB, ContinuousMap.coe_mk]
    split_ifs with h0
    · rw [(f _).2, h0, unitInterval.symm_zero, radial_one]
    · exact A1 _ ⟨_, rimmem _ (y.2.resolve_left h0)⟩
  obtain ⟨FB, hFBp, hFBh⟩ := hS.1 n baseB dataB hdB
  -- Stage C: glue.
  have hcontL : Continuous (fun q : I × boundary n => if q.2.1.1 = 1
      then FB (unitInterval.symm q.1, q.2.1.2) else FA (sigA n q.1 q.2.1)) := by
    refine continuous_if_closed (B := {q : I × boundary n | q.2.1 ∈ horn n})
      (isClosed_eq (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
        continuous_const)
      ((isClosed_horn n).preimage (continuous_subtype_val.comp continuous_snd))
      (fun q hq => q.2.2.resolve_right hq) ?_ ?_ ?_
    · exact Continuous.continuousOn (FB.continuous.comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))
    · exact Continuous.continuousOn (FA.continuous.comp ((continuous_sigA n).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))))
    · rintro ⟨t, ⟨⟨a, x⟩, hb⟩⟩ ha hh
      have ha' : a = 1 := ha
      subst ha'
      have hx : x ∈ rim n := (show ((1 : I), x) ∈ horn n from hh).resolve_left
        (by simp)
      refine (hFBh ⟨(unitInterval.symm t, x), Or.inr hx⟩).trans ?_
      simp only [dataB, ContinuousMap.coe_mk]
      split_ifs with h0
      · have ht := symm_eq_zero' h0
        subst ht
        exact (A2 ⟨((1 : I), x), rimmem _ hx⟩).symm
      · rw [unitInterval.symm_symm]
  let Lam : C(I × boundary n, E) := ⟨_, hcontL⟩
  have Lp : ∀ t b, p (Lam (t, b)) = φ (radial n t b.1) := by
    rintro t ⟨⟨a, x⟩, hb⟩
    simp only [Lam, ContinuousMap.coe_mk]
    split_ifs with ha
    · have ha' : a = 1 := ha
      subst ha'
      rw [hFBp]; simp only [baseB, ContinuousMap.coe_mk, unitInterval.symm_symm]
    · exact A1 t ⟨(a, x), hb.resolve_right ha⟩
  refine ⟨⟨fun b => Lam (0, b), Lam.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    Lam, f, ?_, ?_, Lp, fun b => rfl, ?_, ContinuousMap.Homotopic.refl f⟩
  · intro b
    have := Lp 0 b
    rw [radial_zero] at this
    exact this
  · rintro ⟨⟨a, x⟩, hz⟩
    show Lam (0, ⟨(a, x), _⟩) = s ⟨(a, x), hz⟩
    simp only [Lam, ContinuousMap.coe_mk]
    split_ifs with ha
    · have ha' : a = 1 := ha
      subst ha'
      have hx : x ∈ rim n := hz.resolve_left (by simp)
      refine (hFBh ⟨(unitInterval.symm 0, x), Or.inr hx⟩).trans ?_
      simp only [dataB, ContinuousMap.coe_mk, unitInterval.symm_zero, unitInterval.symm_one,
        one_ne_zero, if_false]
      exact A0 ⟨((1 : I), x), hz⟩
    · exact A0 ⟨(a, x), hz⟩
  · rintro ⟨⟨a, x⟩, hb⟩
    simp only [Lam, ContinuousMap.coe_mk]
    split_ifs with ha
    · have ha' : a = 1 := ha
      subst ha'
      refine (hFBh ⟨(unitInterval.symm 1, x), Or.inl (by simp)⟩).trans ?_
      simp only [dataB, ContinuousMap.coe_mk, unitInterval.symm_one, if_true]
    · exact A2 ⟨(a, x), hb.resolve_right ha⟩

theorem forward {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (p : C(E, X)) (n : ℕ) (φ : C(Cylinder n, X)) (s : C(horn n, E))
    (f : C(boundary n, Fiber p (φ (center n)))) (hP : Prescribes p φ s f) :
    ∃ L : HornLift p φ s, ∃ h : p (L.lift (1, hornCorner n)) = φ (center n),
      Joined (f (boundaryCorner n)) ⟨L.lift (1, hornCorner n), h⟩ := by
  obtain ⟨ext, lift, g, _, h2, h3, h4, h5, ⟨G⟩⟩ := hP
  let L : HornLift p φ s :=
    { lift := ⟨fun q => lift (q.1, hornInclusion n q.2),
        lift.continuous.comp (continuous_fst.prodMk
          ((hornInclusion n).continuous.comp continuous_snd))⟩
      projects := fun t z => h3 t _
      initial := fun z => (h4 _).trans (h2 z) }
  have he : L.lift (1, hornCorner n) = (g (boundaryCorner n)).1 := h5 _
  refine ⟨L, by rw [he]; exact (g _).2, ?_⟩
  have hg : (⟨L.lift (1, hornCorner n), by rw [he]; exact (g _).2⟩ :
      Fiber p (φ (center n))) = g (boundaryCorner n) := Subtype.ext he
  rw [hg]
  exact Joined.symm ⟨{ toFun := fun t => G (t, boundaryCorner n)
                       continuous_toFun := G.continuous.comp
                         (continuous_id.prodMk continuous_const)
                       source' := G.apply_zero _
                       target' := G.apply_one _ }⟩

theorem hornLift_exists {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (p : C(E, X)) (hS : Serre p) (n : ℕ) (φ : C(Cylinder n, X)) (s : C(horn n, E))
    (hs : ∀ z : horn n, p (s z) = φ z.1) : Nonempty (HornLift p φ s) := by
  obtain ⟨σ0, hσp, hσh⟩ := hS.1 n φ s hs
  obtain ⟨Lf, hLp, hL0⟩ := hS.2 n
    ⟨fun q => φ (radial n q.1 q.2), φ.continuous.comp (continuous_radial n)⟩ σ0
    (fun z => by simp only [ContinuousMap.coe_mk, radial_zero]; exact hσp z)
  exact ⟨{ lift := ⟨fun q => Lf (q.1, q.2.1),
              Lf.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp
                continuous_snd))⟩
           projects := fun t z => hLp (t, z.1)
           initial := fun z => (hL0 z.1).trans (hσh z) }⟩

end X182
end OMA.S_mo_306923

theorem OMA.solution : type_of% @OMA.S_mo_306923.main := by
  intro E X _ _ p hS n φ s hs f
  refine ⟨⟨OMA.S_mo_306923.X182.forward p n φ s f, fun ⟨L, h, hj⟩ =>
    OMA.S_mo_306923.X182.backward p hS n φ s f L h hj⟩, fun hall => ?_⟩
  obtain ⟨L⟩ := OMA.S_mo_306923.X182.hornLift_exists p hS n φ s hs
  exact OMA.S_mo_306923.X182.backward p hS n φ s f L
    ((L.projects 1 _).trans (congrArg φ (OMA.S_mo_306923.X182.radial_one n _))) (hall _ _)
