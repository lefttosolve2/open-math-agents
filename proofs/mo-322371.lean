import OMAStatements.S_mo_322371
import Mathlib

namespace W161
open Polynomial

variable {K : Type} [Field K]

noncomputable def gp (e : ℕ → ℕ) (w : ℕ → K) (N : ℕ) : K[X] :=
  ∑ j ∈ Finset.range (N+1), C (w (e j)) * X ^ (e j)

lemma gp_coeff (e : ℕ → ℕ) (he : StrictMono e) (w : ℕ → K) (N m : ℕ) :
    (gp e w N).coeff m = if ∃ j ≤ N, e j = m then w m else 0 := by
  unfold gp
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  split_ifs with h
  · obtain ⟨j, hj, rfl⟩ := h
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; rw [if_neg]; intro h'; exact hb (he.injective h'.symm)
    · intro hj'; simp at hj'; omega
  · apply Finset.sum_eq_zero; intro j hj; rw [if_neg]; intro h'
    exact h ⟨j, by simp at hj; omega, h'.symm⟩

lemma gp_natDegree (e : ℕ → ℕ) (he : StrictMono e) (w : ℕ → K) (N : ℕ) :
    (gp e w N).natDegree ≤ e N := by
  unfold gp
  apply natDegree_sum_le_of_forall_le
  intro j hj
  refine (natDegree_C_mul_X_pow_le _ _).trans ?_
  apply he.monotone; simp at hj; omega

lemma gp_inj (e : ℕ → ℕ) (he : StrictMono e) (w : ℕ → K) (hw : ∀ j, w (e j) ≠ 0)
    (M N : ℕ) (h : gp e w M = gp e w N) : M = N := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := congrArg (fun P => P.coeff (e N)) h
    simp only [gp_coeff e he] at this
    rw [if_neg, if_pos ⟨N, le_rfl, rfl⟩] at this
    · exact hw N this.symm
    · rintro ⟨j, hj, hje⟩; have := he.injective hje; omega
  · have := congrArg (fun P => P.coeff (e M)) h
    simp only [gp_coeff e he] at this
    rw [if_pos ⟨M, le_rfl, rfl⟩, if_neg] at this
    · exact hw M this
    · rintro ⟨j, hj, hje⟩; have := he.injective hje; omega

lemma natDegree_eval_le (Q : K[X][X]) (G : K[X]) (D : ℕ)
    (hD : ∀ i, (Q.coeff i).natDegree ≤ D) :
    (Q.eval G).natDegree ≤ D + Q.natDegree * G.natDegree := by
  rw [eval_eq_sum_range]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  calc natDegree (Q.coeff i * G ^ i) ≤ natDegree (Q.coeff i) + natDegree (G ^ i) :=
        natDegree_mul_le
    _ ≤ D + i * natDegree G := add_le_add (hD i) natDegree_pow_le
    _ ≤ _ := by
        have : i ≤ Q.natDegree := by simp at hi; omega
        have := Nat.mul_le_mul_right (natDegree G) this
        omega

open Classical in
lemma core (e : ℕ → ℕ) (he : StrictMono e)
    (hgrow : ∀ k D : ℕ, ∃ N0, ∀ N ≥ N0, D + k * e N < e (N+1))
    (w : ℕ → K) (hw : ∀ j, w (e j) ≠ 0) (g : PowerSeries K)
    (hg : ∀ n, PowerSeries.coeff n g = if ∃ j, e j = n then w n else 0)
    (Q : K[X][X]) (hQ : Q ≠ 0) :
    Q.eval₂ (coeToPowerSeries.ringHom) g ≠ 0 := by
  intro h0
  set D := (Finset.range (Q.natDegree + 1)).sup (fun i => (Q.coeff i).natDegree) with hDdef
  have hD : ∀ i, (Q.coeff i).natDegree ≤ D := by
    intro i
    by_cases hi : i ≤ Q.natDegree
    · exact Finset.le_sup (f := fun i => (Q.coeff i).natDegree) (by simp; omega)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  obtain ⟨N0, hN0⟩ := hgrow Q.natDegree D
  have tail : ∀ N, (PowerSeries.X : PowerSeries K) ^ (e (N+1)) ∣
      g - (coeToPowerSeries.ringHom (gp e w N)) := by
    intro N
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe, hg, gp_coeff e he]
    by_cases h1 : ∃ j, e j = m
    · obtain ⟨j, rfl⟩ := h1
      have : j ≤ N := by
        by_contra hj
        have := he.monotone (show N + 1 ≤ j by omega)
        omega
      rw [if_pos (show ∃ j', e j' = e j from ⟨j, rfl⟩), if_pos (show ∃ j' ≤ N, e j' = e j from ⟨j, this, rfl⟩), sub_self]
    · rw [if_neg h1, if_neg (fun ⟨j, _, hj⟩ => h1 ⟨j, hj⟩), sub_self]
  have hroot : ∀ N ≥ N0, Q.IsRoot (gp e w N) := by
    intro N hN
    have h1 : (PowerSeries.X : PowerSeries K) ^ (e (N+1)) ∣ coeToPowerSeries.ringHom (Q.eval (gp e w N)) := by
      have hdvd := sub_dvd_eval_sub g (coeToPowerSeries.ringHom (gp e w N))
        (Q.map coeToPowerSeries.ringHom)
      rw [eval_map, eval_map, h0, eval₂_hom, zero_sub] at hdvd
      exact (dvd_neg).mp ((tail N).trans hdvd)
    rw [PowerSeries.X_pow_dvd_iff] at h1
    show Q.eval (gp e w N) = 0
    ext m
    rw [coeff_zero]
    by_cases hm : m < e (N+1)
    · have := h1 m hm
      rwa [coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe] at this
    · apply coeff_eq_zero_of_natDegree_lt
      have h2 := natDegree_eval_le Q (gp e w N) D hD
      have h3 := gp_natDegree e he w N
      have h4 := hN0 N hN
      have h5 := Nat.mul_le_mul_left Q.natDegree h3
      omega
  have hfin := (Q.finite_setOfPred_isRoot hQ).preimage
    (f := gp e w) (fun a _ b _ hab => gp_inj e he w hw a b hab)
  obtain ⟨B, hB⟩ := hfin.bddAbove
  have := hB (show max N0 (B+1) ∈ _ from hroot _ (le_max_left _ _))
  have := le_max_right N0 (B+1)
  omega

end W161

namespace W161
open Polynomial
open scoped RatFunc LaurentSeries

lemma transc_of {K : Type} [Field K] (G : PowerSeries K)
    (h : ∀ Q : K[X][X], Q ≠ 0 → Q.eval₂ (coeToPowerSeries.ringHom) G ≠ 0) :
    Transcendental (RatFunc K) (G : LaurentSeries K) := by
  intro halg
  rw [← IsFractionRing.isAlgebraic_iff K[X] (RatFunc K) (LaurentSeries K)] at halg
  obtain ⟨Q, hQ, hx⟩ := halg
  apply h Q hQ
  have hcomp : (HahnSeries.ofPowerSeries ℤ K).comp (coeToPowerSeries.ringHom) =
      algebraMap K[X] (LaurentSeries K) := by
    refine RingHom.ext fun P => ?_
    simp only [RingHom.comp_apply, coeToPowerSeries.ringHom_apply]
    rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) (LaurentSeries K)]
    exact RatFunc.coe_coe P
  have : HahnSeries.ofPowerSeries ℤ K (Q.eval₂ (coeToPowerSeries.ringHom) G) = 0 := by
    rw [hom_eval₂, hcomp]; exact hx
  exact (HahnSeries.ofPowerSeries_injective) (by rw [this, map_zero])

def ef (j : ℕ) : ℕ := (j+1).factorial

lemma ef_mono : StrictMono ef := by
  apply strictMono_nat_of_lt_succ
  intro j; unfold ef
  rw [Nat.factorial_succ (j+1)]
  have := Nat.factorial_pos (j+1)
  nlinarith

lemma ef_grow : ∀ k D : ℕ, ∃ N0, ∀ N ≥ N0, D + k * ef N < ef (N+1) := by
  intro k D
  refine ⟨k + D, fun N hN => ?_⟩
  unfold ef
  rw [Nat.factorial_succ (N+1)]
  have := Nat.factorial_pos (N+1)
  nlinarith

end W161

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_322371.main := by
  set d : ℕ → Bool := fun n => decide (∃ j, W161.ef j = n) with hd
  have hsum : Summable (fun n => if d n then (2:ℤ_[2])^n else 0) := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop]
    have h2 : ‖(2:ℤ_[2])‖ < 1 := by
      have h := PadicInt.norm_p (p := 2)
      have e2 : ((2:ℕ) : ℤ_[2]) = 2 := by norm_num
      rw [e2] at h
      rw [h]; norm_num
    apply squeeze_zero_norm (a := fun n => ‖(2:ℤ_[2])‖ ^ n)
    · intro n
      split_ifs
      · rw [norm_pow]
      · simp
    · exact tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h2
  refine ⟨fun n _ => d n, PowerSeries.mk (fun _ => ∑' n, if d n then (2:ℤ_[2])^n else 0),
    ∑' n, if d n then (2:ℤ_[2])^n else 0, ?_, ?_, ?_⟩
  · intro m
    rw [PowerSeries.coeff_mk]
    exact hsum.hasSum
  · ext m
    rcases m with _ | m
    · simp [sub_mul]
    · simp [sub_mul, PowerSeries.coeff_succ_X_mul]
  · apply W161.transc_of
    intro Q hQ
    apply W161.core W161.ef W161.ef_mono W161.ef_grow (fun n => (2:ℚ_[2])^n)
      (fun j => pow_ne_zero _ two_ne_zero) _ _ Q hQ
    intro n
    unfold OMA.S_mo_322371.diag
    rw [PowerSeries.coeff_mk]
    simp [hd]
