import OMAStatements.S_mo_331944
import Mathlib

namespace OMA.P331944
open OMA.S_mo_331944 MeasureTheory

noncomputable def dg {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact G.degree v

lemma dc_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    degreeClass G k = Finset.univ.filter (fun v => dg G v = k) := by
  unfold degreeClass dg
  rfl

lemma dg_eq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    dg G v = G.degree v := by
  unfold dg
  convert rfl

lemma dg_lt {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : dg G v < Fintype.card V := by
  classical
  rw [dg_eq]
  exact G.degree_lt_card_verts v

lemma sum_dg_tree {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.IsTree) :
    ∑ v, dg G v = 2 * (Fintype.card V - 1) := by
  classical
  simp only [dg_eq]
  rw [G.sum_degrees_eq_twice_card_edges]
  have := hG.card_edgeFinset
  omega

lemma wsum {V : Type*} [Fintype V] (G : SimpleGraph V) (N : ℕ) (hN : Fintype.card V ≤ N) :
    ∑ j ∈ Finset.range N, (j : ℝ) * ((degreeClass G j).card : ℝ) = ∑ v, (dg G v : ℝ) := by
  have h := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range N) (g := dg G)
    (by intro v _; simp only [Finset.mem_range]; exact lt_of_lt_of_le (dg_lt G v) hN)
    (fun v => (dg G v : ℝ))
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dc_eq, Finset.sum_congr rfl (g := fun _ => (j : ℝ))
    (by intro v hv; simp only [Finset.mem_filter] at hv; simp [hv.2])]
  simp [mul_comm]

lemma fval {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.IsTree) (N : ℕ)
    (hN : Fintype.card V ≤ N) :
    ∑ j ∈ Finset.range N, (j : ℝ) * degreeMass G j =
      2 * ((Fintype.card V : ℝ) - 1) / Fintype.card V := by
  have h1 : ∑ j ∈ Finset.range N, (j : ℝ) * degreeMass G j =
      (∑ j ∈ Finset.range N, (j : ℝ) * ((degreeClass G j).card : ℝ)) / Fintype.card V := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold degreeMass
    ring
  rw [h1, wsum G N hN, ← Nat.cast_sum, sum_dg_tree G hG]
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hG.connected.nonempty
  rw [Nat.cast_mul, Nat.cast_sub hpos]
  push_cast
  ring

lemma bnd {V : Type*} [Fintype V] (G : SimpleGraph V) (j : ℕ) :
    0 ≤ degreeMass G j ∧ degreeMass G j ≤ 1 := by
  unfold degreeMass
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast Finset.card_le_univ _

lemma not_univ {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T.IsTree) (hn : 3 ≤ n) (k : ℕ) :
    (degreeClass T k).card < n := by
  by_contra h
  push Not at h
  have hu : degreeClass T k = Finset.univ :=
    Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by simpa using h))
  have hall : ∀ v, dg T v = k := by
    intro v
    have := Finset.mem_univ v
    rw [← hu, dc_eq] at this
    simpa using this
  have hs := sum_dg_tree T hT
  simp only [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
  rcases (show k ≤ 1 ∨ 2 ≤ k by omega) with h | h
  · have : n * k ≤ n * 1 := Nat.mul_le_mul_left _ h
    omega
  · have : n * 2 ≤ n * k := Nat.mul_le_mul_left _ h
    omega

lemma deg_small {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Connected) (c : ℕ)
    (hc : Fintype.card V = c) (hc2 : c ≤ 2) (v : V) : dg G v = c - 1 := by
  have h1 := dg_lt G v
  rcases (show c ≤ 1 ∨ c = 2 by omega) with h | h
  · omega
  · have : 1 ≤ dg G v := by
      classical
      have hlt : 1 < Fintype.card V := by omega
      obtain ⟨w, hvw⟩ := Fintype.exists_ne_of_one_lt_card hlt v
      obtain ⟨p⟩ := hG.preconnected v w
      rw [dg_eq]
      cases p with
      | nil => exact absurd rfl hvw
      | cons h _ => exact (G.degree_pos_iff_exists_adj v).mpr ⟨_, h⟩
    omega

lemma mass_const {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) (hall : ∀ v, dg G v = d)
    (hne : 1 ≤ Fintype.card V) (j : ℕ) : degreeMass G j = if j = d then 1 else 0 := by
  unfold degreeMass
  rw [dc_eq]
  split_ifs with h
  · subst h
    simp only [hall, Finset.filter_true, Finset.card_univ]
    have : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast (show Fintype.card V ≠ 0 by omega)
    field_simp
  · have : Finset.univ.filter (fun v => dg G v = j) = ∅ := by
      ext v
      simp [hall, Ne.symm h]
    simp [this]

end OMA.P331944

open OMA.S_mo_331944 OMA.P331944 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_331944.main := by
  intro Ω _ μ ν _ _ n k w hw T hT S hS hμ hν
  have hTt : ∀ ω, (T ω).IsTree := fun ω => (hT ω).1.1
  obtain ⟨ω0, hω0⟩ := hS.exists
  constructor
  · intro H
    by_contra hn
    push Not at hn
    have iμ : ∀ j, Integrable (fun ω => degreeMass (T ω) j) μ := fun j =>
      Integrable.of_bound (hμ j) 1 (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [bnd (T ω) j])
    have iν : ∀ j, Integrable (fun ω => degreeMass (S ω) j) ν := fun j =>
      Integrable.of_bound (hν j) 1 (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [bnd (S ω) j])
    have eT : ∫ ω, (∑ j ∈ Finset.range n, (j : ℝ) * degreeMass (T ω) j) ∂μ =
        2 * ((n : ℝ) - 1) / n := by
      rw [integral_congr_ae (ae_of_all _ fun ω => fval (T ω) (hTt ω) n (by simp))]
      simp
    have eS : ∫ ω, (∑ j ∈ Finset.range n, (j : ℝ) * degreeMass (S ω) j) ∂ν ≤
        2 * ((n : ℝ) - 2) / ((n : ℝ) - 1) := by
      have := integral_mono_ae (μ := ν)
        (f := fun ω => ∑ j ∈ Finset.range n, (j : ℝ) * degreeMass (S ω) j)
        (g := fun _ => 2 * ((n : ℝ) - 2) / ((n : ℝ) - 1))
        (integrable_finset_sum _ fun j _ => (iν j).const_mul _) (integrable_const _) ?_
      · simpa using this
      filter_upwards [hS] with ω hω
      have hcard : Fintype.card ↥(degreeClass (T ω) k) = (degreeClass (T ω) k).card :=
        Fintype.card_coe _
      have hle : Fintype.card ↥(degreeClass (T ω) k) ≤ n := by
        rw [hcard]; simpa using Finset.card_le_univ (degreeClass (T ω) k)
      have hm1 : 1 ≤ Fintype.card ↥(degreeClass (T ω) k) := by
        rw [hcard]; exact hω.1.card_pos
      have hmn : Fintype.card ↥(degreeClass (T ω) k) + 1 ≤ n := by
        rw [hcard]; have := not_univ (T ω) (hTt ω) hn k; omega
      show _ ≤ _
      rw [fval (S ω) hω.2.1 n hle]
      set m := Fintype.card ↥(degreeClass (T ω) k)
      have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      have hmn' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have eq : ∫ ω, (∑ j ∈ Finset.range n, (j : ℝ) * degreeMass (T ω) j) ∂μ =
        ∫ ω, (∑ j ∈ Finset.range n, (j : ℝ) * degreeMass (S ω) j) ∂ν := by
      rw [integral_finset_sum _ (fun j _ => (iμ j).const_mul _),
        integral_finset_sum _ (fun j _ => (iν j).const_mul _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, integral_const_mul, H j]
    rw [eq] at eT
    rw [eT] at eS
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_div_iff₀ (by linarith) (by linarith)] at eS
    nlinarith
  · intro hn j
    have hn1 : 1 ≤ n := by
      have := (hTt ω0).connected.nonempty
      exact Fin.pos_iff_nonempty.mpr this
    have hallT : ∀ ω v, dg (T ω) v = n - 1 := fun ω v =>
      deg_small (T ω) (hTt ω).connected n (Fintype.card_fin n) hn v
    have eT : ∀ ω, degreeMass (T ω) j = if j = n - 1 then 1 else 0 := fun ω =>
      mass_const (T ω) (n - 1) (hallT ω) (by simpa using hn1) j
    have eS : ∀ᵐ ω ∂ν, degreeMass (S ω) j = if j = n - 1 then 1 else 0 := by
      filter_upwards [hS] with ω hω
      obtain ⟨v, hv⟩ := hω.1
      have hk : k = n - 1 := by
        rw [dc_eq] at hv
        simp only [Finset.mem_filter] at hv
        rw [← hv.2, hallT]
      have hu : degreeClass (T ω) k = Finset.univ := by
        ext u
        simp [dc_eq, hallT, hk]
      have hcard : Fintype.card ↥(degreeClass (T ω) k) = n := by
        rw [Fintype.card_coe, hu]; simp
      exact mass_const (S ω) (n - 1)
        (deg_small (S ω) hω.2.1.connected n hcard hn) (by omega) j
    rw [integral_congr_ae (ae_of_all _ eT), integral_congr_ae eS]
    simp
