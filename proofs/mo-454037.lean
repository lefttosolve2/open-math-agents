import OMAStatements.S_mo_454037

namespace OMA.X_mo_454037

open Quaternion
open scoped Matrix

/-- the 2 by 2 complex block of a quaternion -/
def blk (q : ℍ[ℝ]) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![⟨q.re, q.imI⟩, ⟨-q.imJ, -q.imK⟩, 0, 0;
     ⟨q.imJ, -q.imK⟩, ⟨q.re, -q.imI⟩, 0, 0;
     0, 0, ⟨q.re, q.imI⟩, ⟨-q.imJ, -q.imK⟩;
     0, 0, ⟨q.imJ, -q.imK⟩, ⟨q.re, -q.imI⟩]

theorem blk_add (p q : ℍ[ℝ]) : blk (p + q) = blk p + blk q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blk] <;> apply Complex.ext <;> simp <;> ring

theorem blk_smul (r : ℝ) (q : ℍ[ℝ]) : blk (r • q) = r • blk q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blk] <;> apply Complex.ext <;> simp <;> ring

theorem blk_mul (p q : ℍ[ℝ]) : blk (p * q) = blk p * blk q := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [blk, Matrix.mul_apply, Fin.sum_univ_four] <;> apply Complex.ext <;> simp <;> ring

theorem blk_one : blk 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blk] <;> rfl

theorem blk_star (q : ℍ[ℝ]) : blk (star q) = (blk q)ᴴ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blk, Matrix.conjTranspose_apply] <;>
    apply Complex.ext <;> simp


noncomputable def rho : ℍ[ℝ] →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun := blk
  map_one' := blk_one
  map_mul' := blk_mul
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp [blk] <;> rfl
  map_add' := blk_add
  commutes' r := by
    change blk (algebraMap ℝ ℍ[ℝ] r) = algebraMap ℝ _ r
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, blk_smul, blk_one]

theorem rho_apply (q : ℍ[ℝ]) : rho q = blk q := rfl

theorem rho_cont : Continuous rho :=
  rho.toLinearMap.continuous_of_finiteDimensional

theorem rho_inj {p q : ℍ[ℝ]} (h : blk p = blk q) : p = q := by
  have h00 := congrFun (congrFun h 0) 0
  have h10 := congrFun (congrFun h 1) 0
  simp [blk, Complex.ext_iff] at h00 h10
  ext <;> simp_all

theorem exp_blk (t : ℝ) (q : ℍ[ℝ]) :
    NormedSpace.exp (t • blk q) = blk (NormedSpace.exp (t • q)) := by
  rw [← blk_smul, ← rho_apply, ← rho_apply]
  have hs := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • q)).map rho rho_cont).tsum_eq
  rw [NormedSpace.exp_eq_tsum ℝ, ← hs]
  congr 1
  ext n : 1
  simp [map_pow]

noncomputable def S : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℂ) := LinearMap.range rho.toLinearMap

theorem mem_S {X : Matrix (Fin 4) (Fin 4) ℂ} : X ∈ S ↔ ∃ q, blk q = X := Iff.rfl

theorem S_closed : IsClosed (S : Set (Matrix (Fin 4) (Fin 4) ℂ)) :=
  Submodule.closed_of_finiteDimensional _

theorem deriv_mem (X : Matrix (Fin 4) (Fin 4) ℂ)
    (h : ∀ t : ℝ, NormedSpace.exp (t • X) ∈ S) : X ∈ S := by
  let _ : NormedRing (Matrix (Fin 4) (Fin 4) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin 4) (Fin 4) ℂ) := Matrix.linftyOpNormedAlgebra
  have hd := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at hd
  have ht := hasDerivAt_iff_tendsto_slope_zero.mp hd
  refine S_closed.mem_of_tendsto ht (Filter.Eventually.of_forall fun t => ?_)
  refine S.smul_mem _ (S.sub_mem ?_ ?_)
  · rw [zero_add]; exact h t
  · exact h 0


theorem blk_sub (p q : ℍ[ℝ]) : blk (p - q) = blk p - blk q := map_sub rho p q

theorem blk_brk (p q : ℍ[ℝ]) : blk p * blk q - blk q * blk p = blk (p * q - q * p) := by
  rw [blk_sub, blk_mul, blk_mul]

theorem blk_eq_zero {q : ℍ[ℝ]} (h : blk q = 0) : q = 0 := by
  have : blk q = blk 0 := by rw [h]; exact (map_zero rho).symm
  exact rho_inj this

theorem mem_u (q : ℍ[ℝ]) : blk q ∈ OMA.S_mo_454037.unitaryLieAlgebra 4 ↔ q.re = 0 := by
  change (blk q)ᴴ = -blk q ↔ _
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [blk, Matrix.conjTranspose_apply, Complex.ext_iff] at h00
    linarith [h00]
  · intro h
    ext i j; fin_cases i <;> fin_cases j <;> simp [blk, Matrix.conjTranspose_apply, h] <;>
      apply Complex.ext <;> simp

theorem unit_mem {q : ℍ[ℝ]} (h : normSq q = 1) : blk q ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [Unitary.mem_iff]
  have e1 : star (blk q) = blk (star q) := (blk_star q).symm
  rw [e1, ← blk_mul, ← blk_mul, Quaternion.star_mul_self, Quaternion.self_mul_star, h]
  exact ⟨by simpa using blk_one, by simpa using blk_one⟩

noncomputable def toU (q : ℍ[ℝ]) (h : normSq q = 1) : Matrix.unitaryGroup (Fin 4) ℂ :=
  ⟨blk q, unit_mem h⟩

noncomputable def G : Subgroup (Matrix.unitaryGroup (Fin 4) ℂ) where
  carrier := {U | ∃ q : ℍ[ℝ], normSq q = 1 ∧ U.1 = blk q}
  mul_mem' := by
    rintro U V ⟨p, hp, hU⟩ ⟨q, hq, hV⟩
    refine ⟨p * q, by rw [map_mul, hp, hq, one_mul], ?_⟩
    change U.1 * V.1 = _
    rw [hU, hV, blk_mul]
  one_mem' := ⟨1, by simp, by change (1 : Matrix (Fin 4) (Fin 4) ℂ) = _; rw [blk_one]⟩
  inv_mem' := by
    rintro U ⟨p, hp, hU⟩
    refine ⟨star p, by rw [Quaternion.normSq_star, hp], ?_⟩
    rw [← Unitary.star_eq_inv, Unitary.coe_star, hU, blk_star]
    rfl

theorem sph_norm (q : Metric.sphere (0 : ℍ[ℝ]) 1) : normSq q.1 = 1 := by
  have h1 := mem_sphere_zero_iff_norm.mp q.2
  rw [Quaternion.normSq_eq_norm_mul_self, h1, one_mul]

theorem G_eq : (G : Set (Matrix.unitaryGroup (Fin 4) ℂ)) =
    Set.range (fun q : Metric.sphere (0 : ℍ[ℝ]) 1 =>
      toU q.1 (sph_norm q)) := by
  ext U
  constructor
  · rintro ⟨q, hq, hU⟩
    have h1 : ‖q‖ = 1 := by
      have := Quaternion.normSq_eq_norm_mul_self q
      rw [hq] at this
      nlinarith [norm_nonneg q]
    exact ⟨⟨q, mem_sphere_zero_iff_norm.mpr h1⟩, Subtype.ext hU.symm⟩
  · rintro ⟨q, rfl⟩
    exact ⟨q.1, sph_norm q, rfl⟩

theorem toU_cont : Continuous (fun q : Metric.sphere (0 : ℍ[ℝ]) 1 =>
      toU q.1 (sph_norm q)) :=
  Continuous.subtype_mk (rho_cont.comp continuous_subtype_val) _

theorem G_conn : IsConnected (G : Set (Matrix.unitaryGroup (Fin 4) ℂ)) := by
  rw [G_eq]
  have hc : IsConnected (Metric.sphere (0 : ℍ[ℝ]) 1) := by
    refine isConnected_sphere ?_ 0 zero_le_one
    rw [Quaternion.rank_eq_four]; norm_num
  have : ConnectedSpace (Metric.sphere (0 : ℍ[ℝ]) 1) := isConnected_iff_connectedSpace.mp hc
  exact isConnected_range toU_cont

theorem G_cpt : IsCompact (G : Set (Matrix.unitaryGroup (Fin 4) ℂ)) := by
  rw [G_eq]
  have : CompactSpace (Metric.sphere (0 : ℍ[ℝ]) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  exact isCompact_range toU_cont


noncomputable def g : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℂ) :=
  S ⊓ OMA.S_mo_454037.unitaryLieAlgebra 4

theorem mem_g {X : Matrix (Fin 4) (Fin 4) ℂ} : X ∈ g ↔ ∃ q : ℍ[ℝ], q.re = 0 ∧ blk q = X := by
  constructor
  · rintro ⟨⟨q, rfl⟩, hu⟩
    exact ⟨q, (mem_u q).mp hu, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨⟨q, rfl⟩, (mem_u q).mpr hq⟩

theorem g_lie : ∀ X ∈ g, ∀ Y ∈ g, X * Y - Y * X ∈ g := by
  intro X hX Y hY
  obtain ⟨p, hp, rfl⟩ := mem_g.mp hX
  obtain ⟨q, hq, rfl⟩ := mem_g.mp hY
  rw [blk_brk]
  refine mem_g.mpr ⟨_, ?_, rfl⟩
  simp [hp, hq]; ring

theorem exp_char : ∀ X : Matrix (Fin 4) (Fin 4) ℂ, X ∈ g ↔
    X ∈ OMA.S_mo_454037.unitaryLieAlgebra 4 ∧
    ∀ t : ℝ, NormedSpace.exp (t • X) ∈
      (Subtype.val '' (G : Set (Matrix.unitaryGroup (Fin 4) ℂ))) := by
  intro X
  constructor
  · intro hX
    obtain ⟨q, hq, rfl⟩ := mem_g.mp hX
    refine ⟨(mem_u q).mpr hq, fun t => ?_⟩
    have hn : normSq (NormedSpace.exp (t • q)) = 1 := by
      rw [Quaternion.normSq_exp]; simp [hq]
    exact ⟨toU _ hn, ⟨_, hn, rfl⟩, (exp_blk t q).symm⟩
  · rintro ⟨hu, h⟩
    refine ⟨deriv_mem X (fun t => ?_), hu⟩
    obtain ⟨U, ⟨q, _, hU⟩, hUX⟩ := h t
    exact ⟨q, by rw [← hUX, hU]; rfl⟩

noncomputable def D : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![1, 1, -1, -1]

theorem D_comm (q : ℍ[ℝ]) : D * blk q = blk q * D := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [D, blk]

theorem D_sq : D * D = 1 := by
  rw [D, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i; fin_cases i <;> simp

theorem D_ct : Dᴴ = D := by
  rw [D, Matrix.diagonal_conjTranspose]
  congr 1; ext i; fin_cases i <;> simp

theorem trace_D (q : ℍ[ℝ]) : (D * blk q).trace = 0 := by
  simp [Matrix.trace, Fin.sum_univ_four, D, blk]

noncomputable def W : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℂ) := g.map (LinearMap.mulLeft ℝ D)

theorem mem_W {Y : Matrix (Fin 4) (Fin 4) ℂ} : Y ∈ W ↔ ∃ q : ℍ[ℝ], q.re = 0 ∧ D * blk q = Y := by
  constructor
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨q, hq, rfl⟩ := mem_g.mp hX
    exact ⟨q, hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨blk q, mem_g.mpr ⟨q, hq, rfl⟩, rfl⟩

theorem re_conj (u q : ℍ[ℝ]) (hq : q.re = 0) : (u * q * star u).re = 0 := by
  simp [hq]; ring

theorem conj_G {U : Matrix.unitaryGroup (Fin 4) ℂ} (hU : U ∈ G) :
    ∃ u : ℍ[ℝ], normSq u = 1 ∧ U.1 = blk u ∧ U.1ᴴ = blk (star u) := by
  obtain ⟨u, hu, h⟩ := hU
  exact ⟨u, hu, h, by rw [h, blk_star]⟩

theorem g_inv : OMA.S_mo_454037.IsGInvariant G g := by
  intro U hU X hX
  obtain ⟨u, -, h1, h2⟩ := conj_G hU
  obtain ⟨q, hq, rfl⟩ := mem_g.mp hX
  rw [h1, ← blk_star, ← blk_mul, ← blk_mul]
  exact mem_g.mpr ⟨_, re_conj u q hq, rfl⟩

theorem W_inv : OMA.S_mo_454037.IsGInvariant G W := by
  intro U hU Y hY
  obtain ⟨u, -, h1, h2⟩ := conj_G hU
  obtain ⟨q, hq, rfl⟩ := mem_W.mp hY
  rw [h1, ← blk_star]
  refine mem_W.mpr ⟨_, re_conj u q hq, ?_⟩
  rw [blk_mul, blk_mul, ← mul_assoc, ← mul_assoc, D_comm u, mul_assoc (blk u) D]

theorem W_le : W ≤ OMA.S_mo_454037.orthoComplement g := by
  intro Y hY
  obtain ⟨q, hq, rfl⟩ := mem_W.mp hY
  have hs : star q = -q := by ext <;> simp [hq]
  refine ⟨?_, fun Z hZ => ?_⟩
  · change (D * blk q)ᴴ = -(D * blk q)
    have hn : blk (-q) = -blk q := map_neg rho q
    rw [Matrix.conjTranspose_mul, D_ct, ← blk_star, hs, hn, neg_mul, ← D_comm]
  · obtain ⟨p, -, rfl⟩ := mem_g.mp hZ
    rw [← blk_star, ← mul_assoc, ← D_comm, mul_assoc, ← blk_mul, trace_D]
    simp


def qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
def qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
def qk : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

theorem qi_re : qi.re = 0 := rfl
theorem qi_i : qi.imI = 1 := rfl
theorem qi_j : qi.imJ = 0 := rfl
theorem qi_k : qi.imK = 0 := rfl
theorem qj_re : qj.re = 0 := rfl
theorem qj_i : qj.imI = 0 := rfl
theorem qj_j : qj.imJ = 1 := rfl
theorem qj_k : qj.imK = 0 := rfl
theorem qk_re : qk.re = 0 := rfl
theorem qk_i : qk.imI = 0 := rfl
theorem qk_j : qk.imJ = 0 := rfl
theorem qk_k : qk.imK = 1 := rfl

theorem decomp (q : ℍ[ℝ]) (hq : q.re = 0) : q = q.imI • qi + q.imJ • qj + q.imK • qk := by
  ext <;> simp [qi_re, qi_i, qi_j, qi_k, qj_re, qj_i, qj_j, qj_k, qk_re, qk_i, qk_j, qk_k, hq]

theorem pick (P : ℍ[ℝ] → Prop) (hs : ∀ (r : ℝ) q, P q → P (r • q)) (v : ℍ[ℝ])
    (hv : v.re = 0) (hv0 : v ≠ 0)
    (h1 : P (v.imI • qi)) (h2 : P (v.imJ • qj)) (h3 : P (v.imK • qk)) :
    P qi ∨ P qj ∨ P qk := by
  have sc : ∀ (r : ℝ) q, r ≠ 0 → P (r • q) → P q := by
    intro r q hr h
    have := hs r⁻¹ _ h
    rwa [smul_smul, inv_mul_cancel₀ hr, one_smul] at this
  by_cases a1 : v.imI = 0
  · by_cases a2 : v.imJ = 0
    · have a3 : v.imK ≠ 0 := by
        intro a3; apply hv0; ext <;> simp [*]
      exact Or.inr (Or.inr (sc _ _ a3 h3))
    · exact Or.inr (Or.inl (sc _ _ a2 h2))
  · exact Or.inl (sc _ _ a1 h1)

theorem spread (P : ℍ[ℝ] → Prop) (hij : P qi → P qj) (hjk : P qj → P qk) (hki : P qk → P qi)
    (h : P qi ∨ P qj ∨ P qk) : P qi ∧ P qj ∧ P qk := by
  rcases h with h | h | h
  · exact ⟨h, hij h, hjk (hij h)⟩
  · exact ⟨hki (hjk h), h, hjk h⟩
  · exact ⟨hki h, hij (hki h), h⟩

section simple
variable {J : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℂ)} (hJ : OMA.S_mo_454037.IsLieIdeal g J)
include hJ

theorem J_brk {a b c : ℍ[ℝ]} (r : ℝ) (hr : r ≠ 0) (h : a * b - b * a = r • c)
    (ha : a.re = 0) (hb : blk b ∈ J) : blk c ∈ J := by
  have := hJ.2 (blk a) (mem_g.mpr ⟨a, ha, rfl⟩) (blk b) hb
  rw [blk_brk, h, blk_smul] at this
  have := J.smul_mem r⁻¹ this
  rwa [smul_smul, inv_mul_cancel₀ hr, one_smul] at this

theorem J_proj {v e c : ℍ[ℝ]} (he : e.re = 0) (hv : blk v ∈ J)
    (h : v + (1 / 4 : ℝ) • (e * (e * v - v * e) - (e * v - v * e) * e) = c) : blk c ∈ J := by
  have h1 := hJ.2 (blk e) (mem_g.mpr ⟨e, he, rfl⟩) (blk v) hv
  rw [blk_brk] at h1
  have h2 := hJ.2 (blk e) (mem_g.mpr ⟨e, he, rfl⟩) _ h1
  rw [blk_brk] at h2
  have := J.add_mem hv (J.smul_mem (1 / 4 : ℝ) h2)
  rwa [← blk_smul, ← blk_add, h] at this

end simple

theorem g_simple : OMA.S_mo_454037.IsSimpleIdeal g g := by
  refine ⟨⟨le_rfl, g_lie⟩, ⟨blk qi, mem_g.mpr ⟨_, rfl, rfl⟩, blk qj, mem_g.mpr ⟨_, rfl, rfl⟩, ?_⟩, ?_⟩
  · rw [blk_brk]
    intro h
    have := congrArg QuaternionAlgebra.imK (blk_eq_zero h)
    simp [qi_re, qi_i, qi_j, qi_k, qj_re, qj_i, qj_j, qj_k, qk_re, qk_i, qk_j, qk_k] at this
  · intro J hJ
    by_cases hb : J = ⊥
    · exact Or.inl hb
    right
    obtain ⟨Z, hZ, hZ0⟩ := (Submodule.ne_bot_iff J).mp hb
    obtain ⟨v, hv, rfl⟩ := mem_g.mp (hJ.1 hZ)
    have hv0 : v ≠ 0 := by rintro rfl; exact hZ0 (map_zero rho)
    have hall := spread (fun q => blk q ∈ J)
      (J_brk hJ (a := qk) 2 two_ne_zero (by ext <;> simp [qi_re, qi_i, qi_j, qi_k, qj_re, qj_i, qj_j, qj_k, qk_re, qk_i, qk_j, qk_k]; norm_num) rfl)
      (J_brk hJ (a := qi) 2 two_ne_zero (by ext <;> simp [qi_re, qi_i, qi_j, qi_k, qj_re, qj_i, qj_j, qj_k, qk_re, qk_i, qk_j, qk_k]; norm_num) rfl)
      (J_brk hJ (a := qj) 2 two_ne_zero (by ext <;> simp [qi_re, qi_i, qi_j, qi_k, qj_re, qj_i, qj_j, qj_k, qk_re, qk_i, qk_j, qk_k]; norm_num) rfl)
      (pick (fun q => blk q ∈ J) (fun r q h => by rw [blk_smul]; exact J.smul_mem r h) v hv hv0
        (J_proj hJ (e := qi) rfl hZ (by ext <;> simp [qi_re, qi_i, qi_j, qi_k, qj_re, qj_i, qj_j, qj_k, qk_re, qk_i, qk_j, qk_k, hv] <;> ring))
        (J_proj hJ (e := qj) rfl hZ (by ext <;> simp [qi_re, qi_i, qi_j, qi_k, qj_re, qj_i, qj_j, qj_k, qk_re, qk_i, qk_j, qk_k, hv] <;> ring))
        (J_proj hJ (e := qk) rfl hZ (by ext <;> simp [qi_re, qi_i, qi_j, qi_k, qj_re, qj_i, qj_j, qj_k, qk_re, qk_i, qk_j, qk_k, hv] <;> ring)))
    apply le_antisymm hJ.1
    intro X hX
    obtain ⟨q, hq, rfl⟩ := mem_g.mp hX
    rw [decomp q hq, blk_add, blk_add, blk_smul, blk_smul, blk_smul]
    exact J.add_mem (J.add_mem (J.smul_mem _ hall.1) (J.smul_mem _ hall.2.1))
      (J.smul_mem _ hall.2.2)


theorem Dlin (a c : ℍ[ℝ]) (r t : ℝ) :
    D * blk (r • a + t • c) = r • (D * blk a) + t • (D * blk c) := by
  rw [blk_add, blk_smul, blk_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]

theorem conj_eq (u v : ℍ[ℝ]) :
    D * blk (u * v * star u) = blk u * (D * blk v) * (blk u)ᴴ := by
  rw [← blk_star, blk_mul, blk_mul, ← mul_assoc, ← mul_assoc, D_comm u, mul_assoc (blk u) D]

section irr
variable {V : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℂ)} (hV : OMA.S_mo_454037.IsGInvariant G V)
include hV

theorem V_conj {u v : ℍ[ℝ]} (hu : normSq u = 1) (h : D * blk v ∈ V) :
    D * blk (u * v * star u) ∈ V := by
  rw [conj_eq]
  exact hV (toU u hu) ⟨u, hu, rfl⟩ _ h

theorem V_proj {v e c : ℍ[ℝ]} (he : normSq e = 1) (hv : D * blk v ∈ V)
    (h : (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • (e * v * star e) = c) : D * blk c ∈ V := by
  rw [← h, Dlin]
  exact V.add_mem (V.smul_mem _ hv) (V.smul_mem _ (V_conj hV he hv))

theorem V_rot {u a c : ℍ[ℝ]} (hu : normSq u = 1) (r t : ℝ) (ht : t ≠ 0)
    (h : u * a * star u = r • a + t • c) (ha : D * blk a ∈ V) : D * blk c ∈ V := by
  have h1 := V_conj hV hu ha
  rw [h, Dlin] at h1
  have h2 := V.sub_mem h1 (V.smul_mem r ha)
  rw [add_sub_cancel_left] at h2
  have := V.smul_mem t⁻¹ h2
  rwa [smul_smul, inv_mul_cancel₀ ht, one_smul] at this

end irr

noncomputable def ui : ℍ[ℝ] := ⟨3 / 5, 4 / 5, 0, 0⟩
noncomputable def uj : ℍ[ℝ] := ⟨3 / 5, 0, 4 / 5, 0⟩
noncomputable def uk : ℍ[ℝ] := ⟨3 / 5, 0, 0, 4 / 5⟩

theorem nq_i : normSq qi = 1 := by rw [Quaternion.normSq_def']; simp [qi_re, qi_i, qi_j, qi_k]
theorem nq_j : normSq qj = 1 := by rw [Quaternion.normSq_def']; simp [qj_re, qj_i, qj_j, qj_k]
theorem nq_k : normSq qk = 1 := by rw [Quaternion.normSq_def']; simp [qk_re, qk_i, qk_j, qk_k]
theorem nu_i : normSq ui = 1 := by rw [Quaternion.normSq_def']; simp [ui]; norm_num
theorem nu_j : normSq uj = 1 := by rw [Quaternion.normSq_def']; simp [uj]; norm_num
theorem nu_k : normSq uk = 1 := by rw [Quaternion.normSq_def']; simp [uk]; norm_num

theorem ui_re : ui.re = 3 / 5 := rfl
theorem ui_i : ui.imI = 4 / 5 := rfl
theorem ui_j : ui.imJ = 0 := rfl
theorem ui_k : ui.imK = 0 := rfl
theorem uj_re : uj.re = 3 / 5 := rfl
theorem uj_i : uj.imI = 0 := rfl
theorem uj_j : uj.imJ = 4 / 5 := rfl
theorem uj_k : uj.imK = 0 := rfl
theorem uk_re : uk.re = 3 / 5 := rfl
theorem uk_i : uk.imI = 0 := rfl
theorem uk_j : uk.imJ = 0 := rfl
theorem uk_k : uk.imK = 4 / 5 := rfl

theorem W_irr : ∀ V : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℂ), V ≤ W →
    OMA.S_mo_454037.IsGInvariant G V → V = ⊥ ∨ V = W := by
  intro V hVW hV
  by_cases hb : V = ⊥
  · exact Or.inl hb
  right
  obtain ⟨Y, hY, hY0⟩ := (Submodule.ne_bot_iff V).mp hb
  obtain ⟨v, hv, rfl⟩ := mem_W.mp (hVW hY)
  have hv0 : v ≠ 0 := by rintro rfl; apply hY0; rw [show blk 0 = 0 from map_zero rho, mul_zero]
  have hall := spread (fun q => D * blk q ∈ V)
    (V_rot hV nu_k (-7 / 25) (24 / 25) (by norm_num) (by ext <;> simp [qi_re, qi_i, qi_j, qi_k, qj_re, qj_i, qj_j, qj_k, qk_re, qk_i, qk_j, qk_k, ui_re, ui_i, ui_j, ui_k, uj_re, uj_i, uj_j, uj_k, uk_re, uk_i, uk_j, uk_k] <;> norm_num))
    (V_rot hV nu_i (-7 / 25) (24 / 25) (by norm_num) (by ext <;> simp [qi_re, qi_i, qi_j, qi_k, qj_re, qj_i, qj_j, qj_k, qk_re, qk_i, qk_j, qk_k, ui_re, ui_i, ui_j, ui_k, uj_re, uj_i, uj_j, uj_k, uk_re, uk_i, uk_j, uk_k] <;> norm_num))
    (V_rot hV nu_j (-7 / 25) (24 / 25) (by norm_num) (by ext <;> simp [qi_re, qi_i, qi_j, qi_k, qj_re, qj_i, qj_j, qj_k, qk_re, qk_i, qk_j, qk_k, ui_re, ui_i, ui_j, ui_k, uj_re, uj_i, uj_j, uj_k, uk_re, uk_i, uk_j, uk_k] <;> norm_num))
    (pick (fun q => D * blk q ∈ V)
      (fun r q h => by rw [blk_smul, Matrix.mul_smul]; exact V.smul_mem r h) v hv hv0
      (V_proj hV nq_i hY (by ext <;> simp [qi_re, qi_i, qi_j, qi_k, qj_re, qj_i, qj_j, qj_k, qk_re, qk_i, qk_j, qk_k, hv] <;> ring))
      (V_proj hV nq_j hY (by ext <;> simp [qi_re, qi_i, qi_j, qi_k, qj_re, qj_i, qj_j, qj_k, qk_re, qk_i, qk_j, qk_k, hv] <;> ring))
      (V_proj hV nq_k hY (by ext <;> simp [qi_re, qi_i, qi_j, qi_k, qj_re, qj_i, qj_j, qj_k, qk_re, qk_i, qk_j, qk_k, hv] <;> ring)))
  apply le_antisymm hVW
  intro X hX
  obtain ⟨q, hq, rfl⟩ := mem_W.mp hX
  rw [decomp q hq, blk_add, blk_add, blk_smul, blk_smul, blk_smul, Matrix.mul_add, Matrix.mul_add,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul]
  exact V.add_mem (V.add_mem (V.smul_mem _ hall.1) (V.smul_mem _ hall.2.1))
    (V.smul_mem _ hall.2.2)


theorem W_ne : W ≠ ⊥ := by
  intro h
  have hm : D * blk qi ∈ W := mem_W.mpr ⟨qi, rfl, rfl⟩
  rw [h, Submodule.mem_bot] at hm
  have := congrFun (congrFun hm 0) 0
  simp [D, blk, qi_re, qi_i, Complex.ext_iff] at this

theorem D_inj : Function.Injective (LinearMap.mulLeft ℝ D) := by
  intro X Y h
  have h' : D * X = D * Y := h
  have := congrArg (D * ·) h'
  simpa [← mul_assoc, D_sq] using this

noncomputable def phi : g ≃ₗ[ℝ] W := Submodule.equivMapOfInjective _ D_inj g

theorem phi_apply (X : g) : (phi X).1 = D * X.1 := rfl

end OMA.X_mo_454037

open OMA.X_mo_454037 in
theorem OMA.solution : type_of% @OMA.S_mo_454037.main := by
  refine ⟨4, G, g, inf_le_right, g_lie, G_conn, G_cpt, exp_char, g, W, g_simple, g_inv, W_le,
    W_inv, W_ne, W_irr, phi, ?_⟩
  intro U hU X Y hXY
  obtain ⟨u, -, h1⟩ := hU
  rw [phi_apply, phi_apply, hXY, h1, ← mul_assoc, ← mul_assoc, D_comm u, mul_assoc (blk u) D]
