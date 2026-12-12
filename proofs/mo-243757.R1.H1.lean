import OMAReductions.R_mo_243757_R1
import Mathlib

open Finset Filter OMA.S_mo_243757 OMA.R_mo_243757_R1
open scoped ENNReal Asymptotics BigOperators Classical

namespace OMA.P_mo_243757_R1_H1

/-! ### Section 1: Basic definitions and helpers -/

private def wt {n : ℕ} (v : Vec n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => v i ≠ 0).card

private def supp {n : ℕ} (v : Vec n) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => v i ≠ 0

private def dot {n : ℕ} (u v : Vec n) : ZMod 2 :=
  ∑ i : Fin n, u i * v i

private lemma mem_ball_iff {n k : ℕ} {v : Vec n} :
    v ∈ ball n k ↔ wt v ≤ k := by
  simp [ball, wt]

private lemma zero_mem_ball (n k : ℕ) : (0 : Vec n) ∈ ball n k := by
  rw [mem_ball_iff]
  simp [wt]

private lemma ball_card_pos (n k : ℕ) : 0 < (ball n k).card :=
  Finset.card_pos.mpr ⟨0, zero_mem_ball n k⟩

private noncomputable def failedSet (n k t : ℕ) : Finset (Fin t → ball n k) :=
  Finset.univ.filter fun f =>
    target n ∉ Submodule.span (ZMod 2) (Set.range fun j => (f j : Vec n))

private noncomputable def failureReal (n k t : ℕ) : ℝ :=
  ((failedSet n k t).card : ℝ) / ((ball n k).card : ℝ) ^ t

private lemma failure_eq_ofReal (n k t : ℕ) :
    failure n k t = ENNReal.ofReal (failureReal n k t) := by
  have hb : (0 : ℝ) < (ball n k).card := by exact_mod_cast ball_card_pos n k
  unfold S_mo_243757.failure failureReal failedSet
  rw [ENNReal.ofReal_div_of_pos (pow_pos hb t), ENNReal.ofReal_pow hb.le]
  simp

private lemma failureReal_nonneg (n k t : ℕ) : 0 ≤ failureReal n k t := by
  unfold failureReal
  positivity

private lemma failureReal_le_one (n k t : ℕ) : failureReal n k t ≤ 1 := by
  unfold failureReal
  have hb : (0 : ℝ) < ((ball n k).card : ℝ) ^ t :=
    pow_pos (by exact_mod_cast ball_card_pos n k) t
  rw [div_le_one hb]
  have hcard : (failedSet n k t).card ≤ (ball n k).card ^ t := by
    calc (failedSet n k t).card
        ≤ (Finset.univ : Finset (Fin t → ball n k)).card := Finset.card_filter_le _ _
      _ = (ball n k).card ^ t := by simp [Fintype.card_pi]
  exact_mod_cast hcard

private lemma failure_le_one (n k t : ℕ) : failure n k t ≤ 1 := by
  rw [failure_eq_ofReal]
  exact (ENNReal.ofReal_le_ofReal (failureReal_le_one n k t)).trans (by simp)

/-! ### Section 2: Lower bound on mean -/

private def stdBasis {n : ℕ} (i : Fin n) : Vec n := Pi.single i 1

private lemma target_eq_stdBasis {n : ℕ} (hn : 0 < n) :
    target n = stdBasis (⟨0, hn⟩ : Fin n) := by
  ext i
  simp only [target, stdBasis, Pi.single_apply]
  by_cases h : i = ⟨0, hn⟩
  · subst h; simp
  · have h0 : i.val ≠ 0 := fun hv => h (Fin.ext hv)
    simp [h, h0]

private lemma card_stdBasis_mem_span_le {n t : ℕ} (f : Fin t → Vec n) :
    (Finset.univ.filter fun i : Fin n =>
      stdBasis i ∈ Submodule.span (ZMod 2) (Set.range f)).card ≤ t := by
  let S : Submodule (ZMod 2) (Vec n) := Submodule.span (ZMod 2) (Set.range f)
  let H : Finset (Fin n) := Finset.univ.filter fun i : Fin n => stdBasis i ∈ S
  have hli : LinearIndependent (ZMod 2) (fun i : H => (⟨stdBasis i.1, (Finset.mem_filter.mp i.2).2⟩ : S)) := by
    have hli_all : LinearIndependent (ZMod 2) (fun i : Fin n => stdBasis i) :=
      Pi.linearIndependent_single_one (Fin n) (ZMod 2)
    have hli_sub : LinearIndependent (ZMod 2) (fun i : H => stdBasis i.1) :=
      hli_all.comp Subtype.val Subtype.val_injective
    exact (LinearIndependent.of_comp S.subtype hli_sub)
  have h1 : H.card ≤ Module.finrank (ZMod 2) S := by
    simpa [Fintype.card_coe] using hli.fintype_card_le_finrank
  have h2 : Module.finrank (ZMod 2) S ≤ t := by
    have hrange : Set.range f = ((Finset.univ.image f : Finset (Vec n)) : Set (Vec n)) := by
      ext x; simp
    have hS : S = Submodule.span (ZMod 2) ((Finset.univ.image f : Finset (Vec n)) : Set (Vec n)) := by
      dsimp only [S]; rw [hrange]
    rw [hS]
    have hle := finrank_span_le_card (R := ZMod 2)
      ((Finset.univ.image f : Finset (Vec n)) : Set (Vec n))
    have hcard : (((Finset.univ.image f : Finset (Vec n)) : Set (Vec n)).toFinset).card =
        (Finset.univ.image f).card := by
      congr 1; ext x; simp
    rw [hcard] at hle
    exact hle.trans (calc (Finset.univ.image f).card
      _ ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_image_le
      _ = t := by simp)
  exact h1.trans h2

private def permVec {n : ℕ} (σ : Equiv.Perm (Fin n)) : Vec n ≃ₗ[ZMod 2] Vec n :=
  LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) σ

private lemma wt_permVec {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Vec n) :
    wt (permVec σ v) = wt v := by
  unfold wt permVec
  apply Finset.card_bij (fun i _ => σ i)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · intro i _ j _ h; exact σ.injective h
  · intro j hj
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa [permVec] using (Finset.mem_filter.mp hj).2⟩

private lemma permVec_stdBasis {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    permVec σ (stdBasis i) = stdBasis (σ.symm i) := by
  ext j
  simp only [permVec, LinearEquiv.funCongrLeft_apply, stdBasis, Pi.single_apply]
  by_cases h : j = σ.symm i
  · subst h; simp
  · have h' : σ j ≠ i := fun heq => h (by rw [← heq, Equiv.symm_apply_apply])
    simp [h, h']

private lemma card_failed_eq_for_coord {n k t : ℕ} (hn : 0 < n) (i : Fin n) :
    (Finset.univ.filter fun f : Fin t → ball n k =>
      stdBasis i ∉ Submodule.span (ZMod 2) (Set.range fun j => (f j : Vec n))).card =
    (failedSet n k t).card := by
  let σ : Equiv.Perm (Fin n) := Equiv.swap (⟨0, hn⟩ : Fin n) i
  let act : (Fin t → ball n k) → (Fin t → ball n k) := fun f j =>
    ⟨permVec σ (f j).1, by
      rw [mem_ball_iff, wt_permVec]
      exact mem_ball_iff.mp (f j).2⟩
  apply Finset.card_bij (fun f _ => act f)
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, failedSet] at hf ⊢
    intro hmem
    apply hf
    have hmap : permVec σ (stdBasis i) = target n := by
      rw [permVec_stdBasis, target_eq_stdBasis hn]
      simp [σ]
    have hrange : (Set.range fun j => (act f j : Vec n)) =
        (permVec σ).toLinearMap '' (Set.range fun j => (f j : Vec n)) := by
      ext x; simp [act]
    rw [hrange, ← Submodule.map_span] at hmem
    rcases hmem with ⟨y, hy, hyx⟩
    have hyi : y = stdBasis i := (permVec σ).injective (hyx.trans hmap.symm)
    exact hyi ▸ hy
  · intro f₁ _ f₂ _ h
    funext j
    apply Subtype.ext
    have hj := congrArg (fun g => (g j).1) h
    exact (permVec σ).injective hj
  · intro g hg
    let f : Fin t → ball n k := fun j =>
      ⟨permVec σ.symm (g j).1, by
        rw [mem_ball_iff, wt_permVec]
        exact mem_ball_iff.mp (g j).2⟩
    refine ⟨f, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, failedSet] at hg ⊢
      intro hmem
      apply hg
      have hmap : permVec σ (stdBasis i) = target n := by
        rw [permVec_stdBasis, target_eq_stdBasis hn]
        simp [σ]
      rw [← hmap]
      have hrange : (Set.range fun j => (g j : Vec n)) =
          (permVec σ).toLinearMap '' (Set.range fun j => (f j : Vec n)) := by
        ext x
        simp only [Set.mem_range, Set.mem_image, f, LinearEquiv.coe_toLinearMap]
        constructor
        · rintro ⟨j, rfl⟩
          refine ⟨permVec σ.symm (g j).1, ⟨j, rfl⟩, ?_⟩
          ext r; simp [permVec]
        · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
          refine ⟨j, ?_⟩
          ext r; simp [permVec]
      rw [hrange, ← Submodule.map_span]
      exact ⟨stdBasis i, hmem, rfl⟩
    · funext j
      apply Subtype.ext
      ext r
      simp [act, f, permVec]

private lemma failureReal_ge_sub_div {n k t : ℕ} (hn : 0 < n) :
    ((n - t : ℕ) : ℝ) / (n : ℝ) ≤ failureReal n k t := by
  have hsum :
      ∑ f : Fin t → ball n k,
        (Finset.univ.filter fun i : Fin n =>
          stdBasis i ∉ Submodule.span (ZMod 2) (Set.range fun j => (f j : Vec n))).card
      = n * (failedSet n k t).card := by
    calc ∑ f : Fin t → ball n k,
          (Finset.univ.filter fun i : Fin n =>
            stdBasis i ∉ Submodule.span (ZMod 2) (Set.range fun j => (f j : Vec n))).card
        = ∑ f : Fin t → ball n k, ∑ i : Fin n,
            if stdBasis i ∉ Submodule.span (ZMod 2) (Set.range fun j => (f j : Vec n)) then 1 else 0 := by
          congr 1; ext f; simp [Finset.card_filter]
      _ = ∑ i : Fin n, ∑ f : Fin t → ball n k,
            if stdBasis i ∉ Submodule.span (ZMod 2) (Set.range fun j => (f j : Vec n)) then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ i : Fin n, (Finset.univ.filter fun f : Fin t → ball n k =>
            stdBasis i ∉ Submodule.span (ZMod 2) (Set.range fun j => (f j : Vec n))).card := by
          congr 1; ext i; simp [Finset.card_filter]
      _ = ∑ _i : Fin n, (failedSet n k t).card := by
          congr 1; ext i; exact card_failed_eq_for_coord hn i
      _ = n * (failedSet n k t).card := by simp
  have hlow : (n - t) * (ball n k).card ^ t ≤ n * (failedSet n k t).card := by
    rw [← hsum]
    have hcard : (Finset.univ : Finset (Fin t → ball n k)).card = (ball n k).card ^ t := by
      simp [Fintype.card_pi]
    rw [← hcard, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro f _
    have hle := card_stdBasis_mem_span_le (fun j : Fin t => (f j : Vec n))
    have hadd := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n)))
      (p := fun i : Fin n => stdBasis i ∈ Submodule.span (ZMod 2) (Set.range fun j => (f j : Vec n)))
    simp only [Finset.card_univ, Fintype.card_fin] at hadd
    omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hb_pos : (0 : ℝ) < ((ball n k).card : ℝ) ^ t :=
    pow_pos (by exact_mod_cast ball_card_pos n k) t
  unfold failureReal
  rw [div_le_div_iff₀ hn_pos hb_pos]
  have hlowR : ((n - t : ℕ) : ℝ) * ((ball n k).card : ℝ) ^ t ≤
      (n : ℝ) * ((failedSet n k t).card : ℝ) := by
    exact_mod_cast hlow
  linarith

private lemma two_mul_sum_sub_range (n : ℕ) :
    2 * ∑ t ∈ Finset.range n, (n - t) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    linarith

private lemma mean_ge_half_n {n k : ℕ} (hn : 0 < n) :
    ENNReal.ofReal ((n : ℝ) / 2) ≤ mean n k := by
  have hsum_le : ∑ t ∈ Finset.range n, failure n k t ≤ mean n k :=
    ENNReal.sum_le_tsum (Finset.range n)
  have hlow : ENNReal.ofReal ((n : ℝ) / 2) ≤ ∑ t ∈ Finset.range n, failure n k t := by
    have h1 : ∑ t ∈ Finset.range n, ENNReal.ofReal (((n - t : ℕ) : ℝ) / (n : ℝ)) ≤
        ∑ t ∈ Finset.range n, failure n k t := by
      apply Finset.sum_le_sum
      intro t _
      rw [failure_eq_ofReal]
      exact ENNReal.ofReal_le_ofReal (failureReal_ge_sub_div hn)
    refine le_trans ?_ h1
    rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← Finset.sum_div, ← Nat.cast_sum]
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_div_iff₀ (by positivity) hn_pos]
    have h2 : (2 : ℝ) * ((∑ t ∈ Finset.range n, (n - t) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) + 1) := by
      exact_mod_cast two_mul_sum_sub_range n
    nlinarith
  exact hlow.trans hsum_le

/-! ### Section 3: Dual vector union bound -/

private def dotLinear {n : ℕ} (u : Vec n) : Vec n →ₗ[ZMod 2] ZMod 2 where
  toFun := dot u
  map_add' x y := by simp [dot, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    congr 1; ext i; ring

private lemma vec_eq_sum_stdBasis {n : ℕ} (v : Vec n) :
    v = ∑ i : Fin n, v i • stdBasis i := by
  ext j
  simp [stdBasis, Pi.single_apply]

private lemma exists_nonzero_orth_of_not_mem_span {n t : ℕ} (f : Fin t → Vec n)
    (h : target n ∉ Submodule.span (ZMod 2) (Set.range f)) :
    ∃ u : Vec n, u ≠ 0 ∧ ∀ j : Fin t, dot u (f j) = 0 := by
  let S : Submodule (ZMod 2) (Vec n) := Submodule.span (ZMod 2) (Set.range f)
  let y : Vec n ⧸ S := S.mkQ (target n)
  have hy : y ≠ 0 := by
    intro hy0
    apply h
    exact (Submodule.Quotient.mk_eq_zero S).mp hy0
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (Submodule.span (ZMod 2) ({y} : Set (Vec n ⧸ S)))
  let proj : (Vec n ⧸ S) →ₗ[ZMod 2] Submodule.span (ZMod 2) ({y} : Set (Vec n ⧸ S)) :=
    Submodule.projectionOnto _ W hW
  let toZ2 : Submodule.span (ZMod 2) ({y} : Set (Vec n ⧸ S)) ≃ₗ[ZMod 2] ZMod 2 :=
    (LinearEquiv.toSpanNonzeroSingleton (ZMod 2) (Vec n ⧸ S) y hy).symm
  let φ : Vec n →ₗ[ZMod 2] ZMod 2 := toZ2.toLinearMap.comp (proj.comp S.mkQ)
  let u : Vec n := fun i => φ (stdBasis i)
  have hφ_eq : ∀ v : Vec n, φ v = dot u v := by
    intro v
    conv_lhs => rw [vec_eq_sum_stdBasis v]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, dot, u]
    congr 1; ext i; ring
  have hφ_target : φ (target n) = 1 := by
    change toZ2 (proj y) = 1
    have hy_mem : y ∈ Submodule.span (ZMod 2) ({y} : Set (Vec n ⧸ S)) :=
      Submodule.subset_span rfl
    have hpy : proj y = ⟨y, hy_mem⟩ := Submodule.projectionOnto_apply_left hW ⟨y, hy_mem⟩
    rw [hpy]
    have h1 : LinearEquiv.toSpanNonzeroSingleton (ZMod 2) (Vec n ⧸ S) y hy 1 = ⟨y, hy_mem⟩ := by
      ext; simp
    rw [← h1]
    exact toZ2.apply_symm_apply 1
  refine ⟨u, ?_, ?_⟩
  · intro hu0
    have h0 : φ (target n) = 0 := by rw [hφ_eq, hu0]; simp [dot]
    rw [hφ_target] at h0
    exact one_ne_zero h0
  · intro j
    rw [← hφ_eq]
    have hfj : f j ∈ S := Submodule.subset_span ⟨j, rfl⟩
    have hmk : S.mkQ (f j) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hfj
    simp [φ, hmk]

private def orthBall (n k : ℕ) (u : Vec n) : Finset (Vec n) :=
  (ball n k).filter fun v => dot u v = 0

private def oddBall (n k : ℕ) (u : Vec n) : Finset (Vec n) :=
  (ball n k).filter fun v => dot u v = 1

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma orthBall_add_oddBall (n k : ℕ) (u : Vec n) :
    (orthBall n k u).card + (oddBall n k u).card = (ball n k).card := by
  have hdisj : Disjoint (orthBall n k u) (oddBall n k u) := by
    unfold orthBall oddBall
    rw [Finset.disjoint_filter]
    intro v _ h0 h1
    rw [h0] at h1
    exact zero_ne_one h1
  have hunion : orthBall n k u ∪ oddBall n k u = ball n k := by
    ext v
    simp only [Finset.mem_union, orthBall, oddBall, Finset.mem_filter]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      rcases zmod2_eq_zero_or_one (dot u v) with h0 | h1
      · exact Or.inl ⟨hv, h0⟩
      · exact Or.inr ⟨hv, h1⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma failureReal_le_sum_orth (n k t : ℕ) :
    failureReal n k t ≤
      ∑ u ∈ Finset.univ.erase (0 : Vec n),
        ((orthBall n k u).card / ((ball n k).card : ℝ)) ^ t := by
  have hsub : failedSet n k t ⊆
      (Finset.univ.erase (0 : Vec n)).biUnion fun u =>
        Finset.univ.filter fun f : Fin t → ball n k => ∀ j : Fin t, dot u (f j : Vec n) = 0 := by
    intro f hf
    simp only [failedSet, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    obtain ⟨u, hu0, hu⟩ := exists_nonzero_orth_of_not_mem_span (fun j => (f j : Vec n)) hf
    exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_erase.mpr ⟨hu0, Finset.mem_univ _⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
  have hcard_u : ∀ u : Vec n,
      (Finset.univ.filter fun f : Fin t → ball n k =>
        ∀ j : Fin t, dot u (f j : Vec n) = 0).card = (orthBall n k u).card ^ t := by
    intro u
    let e : ↥(Finset.univ.filter fun f : Fin t → ball n k =>
          ∀ j : Fin t, dot u (f j : Vec n) = 0) ≃ (Fin t → orthBall n k u) :=
      { toFun := fun f j =>
          ⟨(f.1 j).1, Finset.mem_filter.mpr ⟨(f.1 j).2, (Finset.mem_filter.mp f.2).2 j⟩⟩
        invFun := fun g =>
          ⟨fun j => ⟨(g j).1, (Finset.mem_filter.mp (g j).2).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => (Finset.mem_filter.mp (g j).2).2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.card_coe]
    simpa [Fintype.card_pi] using Fintype.card_congr e
  have hle : (failedSet n k t).card ≤
      ∑ u ∈ Finset.univ.erase (0 : Vec n), (orthBall n k u).card ^ t := by
    calc (failedSet n k t).card
        ≤ ((Finset.univ.erase (0 : Vec n)).biUnion fun u =>
            Finset.univ.filter fun f : Fin t → ball n k => ∀ j : Fin t, dot u (f j : Vec n) = 0).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ u ∈ Finset.univ.erase (0 : Vec n),
            (Finset.univ.filter fun f : Fin t → ball n k =>
              ∀ j : Fin t, dot u (f j : Vec n) = 0).card :=
          Finset.card_biUnion_le
      _ = ∑ u ∈ Finset.univ.erase (0 : Vec n), (orthBall n k u).card ^ t := by
          congr 1; ext u; exact hcard_u u
  unfold failureReal
  have hb : (0 : ℝ) < ((ball n k).card : ℝ) ^ t :=
    pow_pos (by exact_mod_cast ball_card_pos n k) t
  calc ((failedSet n k t).card : ℝ) / ((ball n k).card : ℝ) ^ t
      ≤ (∑ u ∈ Finset.univ.erase (0 : Vec n), ((orthBall n k u).card : ℝ) ^ t) /
          ((ball n k).card : ℝ) ^ t := by
        apply div_le_div_of_nonneg_right _ hb.le
        exact_mod_cast hle
    _ = ∑ u ∈ Finset.univ.erase (0 : Vec n),
          ((orthBall n k u).card / ((ball n k).card : ℝ)) ^ t := by
        rw [Finset.sum_div]
        congr 1; ext u; rw [div_pow]


/-! ### Section 4: Combinatorial bounds on ball and parity counts -/

private lemma card_layer (n r : ℕ) :
    (Finset.univ.filter fun v : Vec n => wt v = r).card = n.choose r := by
  have hbij : (Finset.univ.filter fun v : Vec n => wt v = r).card =
      ((Finset.univ : Finset (Fin n)).powersetCard r).card := by
    apply Finset.card_bij (fun v _ => supp v)
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hv⟩
    · intro v₁ _ v₂ _ h
      ext i
      have hi : i ∈ supp v₁ ↔ i ∈ supp v₂ := by rw [h]
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases zmod2_eq_zero_or_one (v₁ i) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (v₂ i) with h2 | h2 <;> simp_all
    · intro A hA
      obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp hA
      let v : Vec n := fun i => if i ∈ A then 1 else 0
      have hsupp : supp v = A := by
        ext i; by_cases hi : i ∈ A <;> simp [supp, v, hi]
      refine ⟨v, ?_, hsupp⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by change (supp v).card = r; rw [hsupp, hcard]⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_ball_eq_sum_choose (n k : ℕ) :
    (ball n k).card = ∑ r ∈ Finset.range (k + 1), n.choose r := by
  have hfib := Finset.card_eq_sum_card_fiberwise (s := ball n k) (t := Finset.range (k + 1))
    (f := wt) (fun v hv => Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_ball_iff.mp hv)))
  rw [hfib]
  apply Finset.sum_congr rfl
  intro r hr
  have hrk : r ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  rw [← card_layer n r]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_ball_iff]
  exact ⟨And.right, fun h => ⟨h ▸ hrk, h⟩⟩

private lemma two_mul_ball_card_le {n k : ℕ} (hk : 4 * k ≤ n) :
    2 * (ball n k).card ≤ 3 * n.choose k := by
  rw [card_ball_eq_sum_choose]
  induction k with
  | zero => simp
  | succ m ih =>
    have hm : 4 * m ≤ n := by omega
    have ihm := ih hm
    rw [Finset.sum_range_succ]
    have hstep : 3 * n.choose m ≤ n.choose (m + 1) := by
      have hmul : n.choose (m + 1) * (m + 1) = n.choose m * (n - m) :=
        Nat.choose_succ_right_eq n m
      have h1 : 3 * (m + 1) ≤ n - m := by omega
      have h2 : 3 * n.choose m * (m + 1) ≤ n.choose (m + 1) * (m + 1) := by
        calc 3 * n.choose m * (m + 1)
            = n.choose m * (3 * (m + 1)) := by ring
          _ ≤ n.choose m * (n - m) := Nat.mul_le_mul_left _ h1
          _ = n.choose (m + 1) * (m + 1) := hmul.symm
      exact Nat.le_of_mul_le_mul_right h2 (Nat.succ_pos m)
    omega

private lemma card_layer_inter (n r a : ℕ) (S : Finset (Fin n)) (har : a ≤ r) :
    (Finset.univ.filter fun v : Vec n => wt v = r ∧ (supp v ∩ S).card = a).card =
      S.card.choose a * (n - S.card).choose (r - a) := by
  have hbij : (Finset.univ.filter fun v : Vec n => wt v = r ∧ (supp v ∩ S).card = a).card =
      (S.powersetCard a ×ˢ (Finset.univ \ S).powersetCard (r - a)).card := by
    apply Finset.card_bij (fun v _ => (supp v ∩ S, supp v \ S))
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨hwt, ha⟩ := hv
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
      refine ⟨⟨Finset.inter_subset_right, ha⟩, ?_, ?_⟩
      · intro i hi
        rw [Finset.mem_sdiff] at hi ⊢
        exact ⟨Finset.mem_univ _, hi.2⟩
      · have hpart := Finset.card_sdiff_add_card_inter (supp v) S
        change (supp v).card = r at hwt
        change (supp v \ S).card = r - a
        omega
    · intro v₁ _ v₂ _ h
      have h1 : supp v₁ ∩ S = supp v₂ ∩ S := congrArg Prod.fst h
      have h2 : supp v₁ \ S = supp v₂ \ S := congrArg Prod.snd h
      have hsupp : supp v₁ = supp v₂ := by
        rw [← Finset.sdiff_union_inter (supp v₁) S, ← Finset.sdiff_union_inter (supp v₂) S, h1, h2]
      ext i
      have hi : i ∈ supp v₁ ↔ i ∈ supp v₂ := by rw [hsupp]
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases zmod2_eq_zero_or_one (v₁ i) with hv1 | hv1 <;>
        rcases zmod2_eq_zero_or_one (v₂ i) with hv2 | hv2 <;> simp_all
    · intro p hp
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hp
      obtain ⟨⟨hAS, hAc⟩, ⟨hBS, hBc⟩⟩ := hp
      let v : Vec n := fun i => if i ∈ p.1 ∪ p.2 then 1 else 0
      have hsupp : supp v = p.1 ∪ p.2 := by
        ext i
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, v]
        by_cases hi : i ∈ p.1 ∪ p.2 <;> simp [hi]
      have hdisj : Disjoint p.1 p.2 := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        exact (Finset.mem_sdiff.mp (hBS hi2)).2 (hAS hi1)
      have hinter : supp v ∩ S = p.1 := by
        ext i
        simp only [hsupp, Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hi1 | hi2, hiS⟩
          · exact hi1
          · exact absurd hiS (Finset.mem_sdiff.mp (hBS hi2)).2
        · intro hi1; exact ⟨Or.inl hi1, hAS hi1⟩
      have hsdiff : supp v \ S = p.2 := by
        ext i
        simp only [hsupp, Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hi1 | hi2, hiS⟩
          · exact absurd (hAS hi1) hiS
          · exact hi2
        · intro hi2; exact ⟨Or.inr hi2, (Finset.mem_sdiff.mp (hBS hi2)).2⟩
      refine ⟨v, ?_, Prod.ext hinter hsdiff⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, by rw [hinter, hAc]⟩
      change (supp v).card = r
      rw [hsupp, Finset.card_union_of_disjoint hdisj, hAc, hBc]
      omega
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]

private lemma dot_eq_one_iff_odd {n : ℕ} (u v : Vec n) :
    dot u v = 1 ↔ Odd (supp v ∩ supp u).card := by
  have hdot : dot u v = ((supp v ∩ supp u).card : ZMod 2) := by
    unfold dot
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun i : Fin n => i ∈ supp v ∩ supp u)]
    have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∈ supp v ∩ supp u), u i * v i =
        ((supp v ∩ supp u).card : ZMod 2) := by
      have hfilt : Finset.univ.filter (fun i : Fin n => i ∈ supp v ∩ supp u) = supp v ∩ supp u := by
        ext i; simp
      rw [hfilt]
      calc ∑ i ∈ supp v ∩ supp u, u i * v i
          = ∑ _i ∈ supp v ∩ supp u, (1 : ZMod 2) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.mem_inter] at hi
            simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            rcases zmod2_eq_zero_or_one (u i) with hu | hu <;>
              rcases zmod2_eq_zero_or_one (v i) with hv | hv <;> simp_all
        _ = ((supp v ∩ supp u).card : ZMod 2) := by simp
    have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ supp v ∩ supp u), u i * v i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter, supp,
        not_and, not_not] at hi
      by_cases hv : v i = 0
      · simp [hv]
      · have hu : u i = 0 := hi hv
        simp [hu]
    rw [h1, h2, add_zero]
  rw [hdot]
  have hmod : ∀ m : ℕ, ((m : ZMod 2) = 1 ↔ Odd m) := by
    intro m
    rw [Nat.odd_iff]
    have hcast : (m : ZMod 2) = ((m % 2 : ℕ) : ZMod 2) := by
      conv_lhs => rw [← Nat.div_add_mod m 2]
      push_cast
      have h2 : (2 : ZMod 2) = 0 := by decide
      simp [h2]
    rw [hcast]
    have hlt : m % 2 < 2 := Nat.mod_lt m (by decide)
    interval_cases (m % 2) <;> decide
  exact hmod _

private lemma choose_ratio_ge {N d m : ℕ} {B : ℝ} (hB : 0 < B)
    (_hdN : d ≤ N) (hmN : m ≤ N)
    (hlow : ∀ j < m, B ≤ (N - j : ℝ))
    (hprod : (m : ℝ) * (d : ℝ) ≤ B) (hdB : (d : ℝ) ≤ B) :
    1 - (m : ℝ) * (d : ℝ) / B ≤ ((N - d).choose m : ℝ) / (N.choose m : ℝ) := by
  induction m with
  | zero => simp
  | succ r ih =>
    have hrN : r ≤ N := by omega
    have hlow_r : ∀ j < r, B ≤ (N - j : ℝ) := fun j hj => hlow j (Nat.lt_succ_of_lt hj)
    have hprod_r : (r : ℝ) * (d : ℝ) ≤ B := by
      have : (r : ℝ) ≤ (r + 1 : ℕ) := by exact_mod_cast Nat.le_succ r
      nlinarith
    have ihr := ih hrN hlow_r hprod_r
    have hNr : (0 : ℝ) < (N - r : ℝ) := lt_of_lt_of_le hB (hlow r (Nat.lt_succ_self r))
    have hchoose_pos : (0 : ℝ) < (N.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrN
    have hchoose_succ_pos : (0 : ℝ) < (N.choose (r + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hmN
    have hrec1 : ((N - d).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) =
        ((N - d).choose r : ℝ) * ((N - d - r : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq (N - d) r
    have hrec2 : (N.choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) =
        (N.choose r : ℝ) * ((N - r : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq N r
    have hfac : ((N - d).choose (r + 1) : ℝ) / (N.choose (r + 1) : ℝ) =
        (((N - d).choose r : ℝ) / (N.choose r : ℝ)) * (((N - d - r : ℕ) : ℝ) / ((N - r : ℕ) : ℝ)) := by
      have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hNr' : ((N - r : ℕ) : ℝ) ≠ 0 := by
        rw [Nat.cast_sub hrN]; exact hNr.ne'
      field_simp [hchoose_pos.ne', hchoose_succ_pos.ne', hr1, hNr']
      nlinarith
    rw [hfac]
    have hstep_ge : 1 - (d : ℝ) / B ≤ ((N - d - r : ℕ) : ℝ) / ((N - r : ℕ) : ℝ) := by
      rw [Nat.cast_sub hrN]
      have hle_B : B ≤ (N : ℝ) - r := hlow r (Nat.lt_succ_self r)
      have hd_le_Nr : (d : ℝ) ≤ (N : ℝ) - r := hdB.trans hle_B
      have hsub_ge : (N : ℝ) - r - d ≤ ((N - d - r : ℕ) : ℝ) := by
        by_cases h : d + r ≤ N
        · rw [Nat.sub_sub, Nat.cast_sub h, Nat.cast_add]; ring_nf; rfl
        · have : (N : ℝ) < d + r := by exact_mod_cast Nat.lt_of_not_ge h
          linarith
      calc 1 - (d : ℝ) / B
          ≤ 1 - (d : ℝ) / ((N : ℝ) - r) := by
            have : (d : ℝ) / ((N : ℝ) - r) ≤ (d : ℝ) / B :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg d) hB hle_B
            linarith
        _ = ((N : ℝ) - r - d) / ((N : ℝ) - r) := by
            rw [sub_div, div_self hNr.ne']
        _ ≤ ((N - d - r : ℕ) : ℝ) / ((N : ℝ) - r) :=
            div_le_div_of_nonneg_right hsub_ge hNr.le
    have h1_nonneg : 0 ≤ 1 - (r : ℝ) * (d : ℝ) / B := by
      rw [sub_nonneg, div_le_one hB]; exact hprod_r
    have h2_nonneg : 0 ≤ 1 - (d : ℝ) / B := by
      rw [sub_nonneg, div_le_one hB]; exact hdB
    calc 1 - ((r + 1 : ℕ) : ℝ) * (d : ℝ) / B
        ≤ (1 - (r : ℝ) * (d : ℝ) / B) * (1 - (d : ℝ) / B) := by
          push_cast
          have hsq : 0 ≤ (r : ℝ) * (d : ℝ) / B * ((d : ℝ) / B) := by positivity
          have hexp : (1 - (r : ℝ) * (d : ℝ) / B) * (1 - (d : ℝ) / B) =
              1 - ((r : ℝ) + 1) * (d : ℝ) / B + (r : ℝ) * (d : ℝ) / B * ((d : ℝ) / B) := by ring
          linarith
      _ ≤ (((N - d).choose r : ℝ) / (N.choose r : ℝ)) * (((N - d - r : ℕ) : ℝ) / ((N - r : ℕ) : ℝ)) :=
          mul_le_mul ihr hstep_ge h2_nonneg (by positivity)

private lemma unimodal_odd_sum {k m : ℕ} {p : ℕ → ℝ} (hmk : m ≤ k)
    (hp : ∀ a, 0 ≤ p a)
    (hinc : ∀ a < m, p a ≤ p (a + 1))
    (hdec : ∀ a, m ≤ a → a < k → p (a + 1) ≤ p a) :
    ∑ a ∈ Finset.range (k + 1), p a ≤
      p m + 2 * ∑ a ∈ (Finset.range (k + 1)).filter Odd, p a := by
  have hpart : ∑ a ∈ Finset.range (k + 1), p a =
      ∑ a ∈ (Finset.range (k + 1)).filter Even, p a +
      ∑ a ∈ (Finset.range (k + 1)).filter Odd, p a := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (k + 1)) Even]
    congr 2; ext a; simp [Nat.not_even_iff_odd]
  rw [hpart]
  suffices heven : ∑ a ∈ (Finset.range (k + 1)).filter Even, p a ≤
      p m + ∑ a ∈ (Finset.range (k + 1)).filter Odd, p a by linarith
  let E := (Finset.range (k + 1)).filter Even
  let O := (Finset.range (k + 1)).filter Odd
  have hlt : ∑ a ∈ E.filter (· < m), p a ≤ ∑ b ∈ O.filter (· ≤ m), p b := by
    calc ∑ a ∈ E.filter (· < m), p a
        ≤ ∑ a ∈ E.filter (· < m), p (a + 1) := by
          apply Finset.sum_le_sum
          intro a ha
          exact hinc a (Finset.mem_filter.mp ha).2
      _ = ∑ b ∈ (E.filter (· < m)).image (· + 1), p b := by
          rw [Finset.sum_image]
          intro a₁ _ a₂ _ h; dsimp at h; omega
      _ ≤ ∑ b ∈ O.filter (· ≤ m), p b := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro b hb
            rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
            obtain ⟨haE, ham⟩ := Finset.mem_filter.mp ha
            obtain ⟨_, haEven⟩ := Finset.mem_filter.mp haE
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
              haEven.add_one⟩, by omega⟩
          · intro b _ _; exact hp b
  have hgt : ∑ a ∈ E.filter (m < ·), p a ≤ ∑ b ∈ O.filter (m ≤ ·), p b := by
    calc ∑ a ∈ E.filter (m < ·), p a
        ≤ ∑ a ∈ E.filter (m < ·), p (a - 1) := by
          apply Finset.sum_le_sum
          intro a ha
          obtain ⟨haE, hma⟩ := Finset.mem_filter.mp ha
          have hak : a ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp haE).1)
          have hstep := hdec (a - 1) (by omega) (by omega)
          rwa [Nat.sub_add_cancel (by omega)] at hstep
      _ = ∑ b ∈ (E.filter (m < ·)).image (· - 1), p b := by
          rw [Finset.sum_image]
          intro a₁ ha₁ a₂ ha₂ h
          have h1 : m < a₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp ha₁)).2
          have h2 : m < a₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp ha₂)).2
          dsimp at h; omega
      _ ≤ ∑ b ∈ O.filter (m ≤ ·), p b := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro b hb
            rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
            obtain ⟨haE, hma⟩ := Finset.mem_filter.mp ha
            obtain ⟨har, haEven⟩ := Finset.mem_filter.mp haE
            have hak : a ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp har)
            have hodd : Odd (a - 1) := by
              rcases haEven with ⟨r, hr⟩
              refine ⟨r - 1, ?_⟩
              omega
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
              hodd⟩, by omega⟩
          · intro b _ _; exact hp b
  have hE_split : ∑ a ∈ E, p a ≤ ∑ a ∈ E.filter (· < m), p a + ∑ a ∈ E.filter (m < ·), p a +
      if Even m then p m else 0 := by
    have h1 : ∑ a ∈ E, p a = ∑ a ∈ E.filter (· < m), p a + ∑ a ∈ E.filter (fun a => ¬ a < m), p a :=
      (Finset.sum_filter_add_sum_filter_not E (· < m) p).symm
    have h2 : ∑ a ∈ E.filter (fun a => ¬ a < m), p a =
        ∑ a ∈ (E.filter (fun a => ¬ a < m)).filter (m < ·), p a +
        ∑ a ∈ (E.filter (fun a => ¬ a < m)).filter (fun a => ¬ m < a), p a :=
      (Finset.sum_filter_add_sum_filter_not _ (m < ·) p).symm
    have hf1 : (E.filter (fun a => ¬ a < m)).filter (m < ·) = E.filter (m < ·) := by
      ext a; simp only [Finset.mem_filter]
      constructor
      · intro h; exact ⟨h.1.1, h.2⟩
      · intro h; exact ⟨⟨h.1, by omega⟩, h.2⟩
    have hf2 : (E.filter (fun a => ¬ a < m)).filter (fun a => ¬ m < a) = E.filter (· = m) := by
      ext a; simp only [Finset.mem_filter]; constructor <;> intro h
      · exact ⟨h.1.1, by omega⟩
      · exact ⟨⟨h.1, by omega⟩, by omega⟩
    have hm_sum : ∑ a ∈ E.filter (· = m), p a = if Even m then p m else 0 := by
      by_cases hmE : Even m
      · have heq : E.filter (· = m) = {m} := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_singleton, E, Finset.mem_range]
          constructor
          · exact And.right
          · rintro rfl; exact ⟨⟨by omega, hmE⟩, rfl⟩
        rw [heq, Finset.sum_singleton, if_pos hmE]
      · have heq : E.filter (· = m) = ∅ := by
          ext a
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, E]
          rintro ⟨⟨_, haE⟩, rfl⟩
          exact hmE haE
        rw [heq, Finset.sum_empty, if_neg hmE]
    rw [h1, h2, hf1, hf2, hm_sum]
    linarith
  have hO_sum : ∑ b ∈ O.filter (· ≤ m), p b + ∑ b ∈ O.filter (m ≤ ·), p b =
      ∑ b ∈ O, p b + if Odd m then p m else 0 := by
    rw [← Finset.sum_union_inter]
    have hunion : O.filter (· ≤ m) ∪ O.filter (m ≤ ·) = O := by
      ext b; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
      · intro hb; exact (le_total b m).imp (fun h => ⟨hb, h⟩) (fun h => ⟨hb, h⟩)
    have hinter : O.filter (· ≤ m) ∩ O.filter (m ≤ ·) = O.filter (· = m) := by
      ext b; simp only [Finset.mem_inter, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hb, h1⟩, ⟨_, h2⟩⟩; exact ⟨hb, le_antisymm h1 h2⟩
      · rintro ⟨hb, rfl⟩; exact ⟨⟨hb, le_rfl⟩, ⟨hb, le_rfl⟩⟩
    rw [hunion, hinter]
    congr 1
    by_cases hmO : Odd m
    · have heq : O.filter (· = m) = {m} := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_singleton, O, Finset.mem_range]
        constructor
        · exact And.right
        · rintro rfl; exact ⟨⟨by omega, hmO⟩, rfl⟩
      rw [heq, Finset.sum_singleton, if_pos hmO]
    · have heq : O.filter (· = m) = ∅ := by
        ext b
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, O]
        rintro ⟨⟨_, hbO⟩, rfl⟩
        exact hmO hbO
      rw [heq, Finset.sum_empty, if_neg hmO]
  by_cases hmE : Even m
  · have hmO : ¬ Odd m := by rwa [← Nat.not_even_iff_odd, not_not]
    simp only [if_pos hmE, if_neg hmO, add_zero] at hE_split hO_sum
    linarith
  · have hmO : Odd m := Nat.not_even_iff_odd.mp hmE
    simp only [if_neg hmE, if_pos hmO, add_zero] at hE_split hO_sum
    linarith

private lemma orth_ratio_le_one_sub {n k : ℕ} {u : Vec n} {c : ℝ}
    (hc : c ≤ ((oddBall n k u).card : ℝ) / ((ball n k).card : ℝ)) :
    ((orthBall n k u).card : ℝ) / ((ball n k).card : ℝ) ≤ 1 - c := by
  have hb : (0 : ℝ) < (ball n k).card := by exact_mod_cast ball_card_pos n k
  have hadd : ((orthBall n k u).card : ℝ) + ((oddBall n k u).card : ℝ) = (ball n k).card := by
    exact_mod_cast orthBall_add_oddBall n k u
  have h1 : ((orthBall n k u).card : ℝ) / (ball n k).card +
      ((oddBall n k u).card : ℝ) / (ball n k).card = 1 := by
    rw [← add_div, hadd, div_self hb.ne']
  linarith

private lemma orth_ratio_le_exp {n k : ℕ} {u : Vec n} {c : ℝ}
    (hc : c ≤ ((oddBall n k u).card : ℝ) / ((ball n k).card : ℝ)) :
    ((orthBall n k u).card : ℝ) / ((ball n k).card : ℝ) ≤ Real.exp (-c) := by
  calc ((orthBall n k u).card : ℝ) / ((ball n k).card : ℝ)
      ≤ 1 - c := orth_ratio_le_one_sub hc
    _ = -c + 1 := by ring
    _ ≤ Real.exp (-c) := Real.add_one_le_exp (-c)

private lemma orth_ratio_regime1 {n k : ℕ} {u : Vec n}
    (hk1 : 1 ≤ k) (hkn : 4 * k ≤ n) (hw1 : 1 ≤ wt u) (hw : 4 * k * wt u ≤ n) :
    ((orthBall n k u).card : ℝ) / ((ball n k).card : ℝ) ≤
      Real.exp (-((1 / 3 : ℝ) * (wt u : ℝ) * (k : ℝ) / (n : ℝ))) := by
  apply orth_ratio_le_exp
  set w := wt u
  have hkw : 4 * (k * w) ≤ n := by linarith
  have hw_le_n : 4 * w ≤ n := by
    have : w ≤ k * w := Nat.le_mul_of_pos_left w (by omega)
    omega
  have hsub : (Finset.univ.filter fun v : Vec n => wt v = k ∧ (supp v ∩ supp u).card = 1) ⊆
      oddBall n k u := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine Finset.mem_filter.mpr ⟨mem_ball_iff.mpr hv.1.le, ?_⟩
    rw [dot_eq_one_iff_odd, hv.2]
    exact odd_one
  have hodd_ge : w * (n - w).choose (k - 1) ≤ (oddBall n k u).card := by
    have hc := Finset.card_le_card hsub
    rw [card_layer_inter n k 1 (supp u) hk1] at hc
    change w.choose 1 * (n - w).choose (k - 1) ≤ (oddBall n k u).card at hc
    simpa using hc
  have hratio : (1 / 2 : ℝ) ≤ ((n - w).choose (k - 1) : ℝ) / ((n - 1).choose (k - 1) : ℝ) := by
    have hB : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by
      have : 0 < n - k := by omega
      exact_mod_cast this
    have hcr := choose_ratio_ge (N := n - 1) (d := w - 1) (m := k - 1) (B := ((n - k : ℕ) : ℝ))
      hB (by omega) (by omega)
      (fun j hj => by
        have h1 : n - k ≤ n - 1 - j := by omega
        have h2 : ((n - k : ℕ) : ℝ) ≤ ((n - 1 - j : ℕ) : ℝ) := by exact_mod_cast h1
        rw [Nat.cast_sub (by omega : j ≤ n - 1)] at h2
        exact h2)
      (by
        have h1 : (k - 1) * (w - 1) ≤ n - k := by
          have : (k - 1) * (w - 1) ≤ k * w := Nat.mul_le_mul (Nat.sub_le k 1) (Nat.sub_le w 1)
          omega
        exact_mod_cast h1)
      (by
        have h1 : w - 1 ≤ n - k := by
          have : w ≤ k * w := Nat.le_mul_of_pos_left w (by omega)
          omega
        exact_mod_cast h1)
    have hsub_eq : n - 1 - (w - 1) = n - w := by omega
    rw [hsub_eq] at hcr
    have hhalf : ((k - 1 : ℕ) : ℝ) * ((w - 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hB (by positivity)]
      have h1 : 2 * ((k - 1) * (w - 1)) ≤ n - k := by
        have : (k - 1) * (w - 1) ≤ k * w := Nat.mul_le_mul (Nat.sub_le k 1) (Nat.sub_le w 1)
        omega
      have h2 : (2 : ℝ) * (((k - 1 : ℕ) : ℝ) * ((w - 1 : ℕ) : ℝ)) ≤ ((n - k : ℕ) : ℝ) := by
        exact_mod_cast h1
      linarith
    linarith
  have hchoose_id : (k : ℝ) * (n.choose k : ℝ) = (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
    have h1 : k - 1 + 1 = k := by omega
    have h2 : n - 1 + 1 = n := by omega
    rw [h1, h2] at h
    have h' : k * n.choose k = n * (n - 1).choose (k - 1) := by linarith
    exact_mod_cast h'
  have hball_le : (2 : ℝ) * (ball n k).card ≤ (3 : ℝ) * (n.choose k : ℝ) := by
    exact_mod_cast two_mul_ball_card_le hkn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hb_pos : (0 : ℝ) < (ball n k).card := by exact_mod_cast ball_card_pos n k
  have hc_pos : (0 : ℝ) < ((n - 1).choose (k - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ n - 1)
  have hodd_R : (w : ℝ) * ((n - w).choose (k - 1) : ℝ) ≤ (oddBall n k u).card := by
    exact_mod_cast hodd_ge
  have hnw_ge : (1 / 2 : ℝ) * ((n - 1).choose (k - 1) : ℝ) ≤ ((n - w).choose (k - 1) : ℝ) := by
    rwa [le_div_iff₀ hc_pos] at hratio
  rw [div_le_div_iff₀ hn_pos hb_pos]
  have hstep1 : (1 / 2 : ℝ) * (w : ℝ) * (k : ℝ) * (n.choose k : ℝ) ≤
      (n : ℝ) * ((oddBall n k u).card : ℝ) := by
    calc (1 / 2 : ℝ) * (w : ℝ) * (k : ℝ) * (n.choose k : ℝ)
        = (1 / 2 : ℝ) * (w : ℝ) * ((k : ℝ) * (n.choose k : ℝ)) := by ring
      _ = (1 / 2 : ℝ) * (w : ℝ) * ((n : ℝ) * ((n - 1).choose (k - 1) : ℝ)) := by rw [hchoose_id]
      _ = (n : ℝ) * ((w : ℝ) * ((1 / 2 : ℝ) * ((n - 1).choose (k - 1) : ℝ))) := by ring
      _ ≤ (n : ℝ) * ((w : ℝ) * ((n - w).choose (k - 1) : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ hn_pos.le
          exact mul_le_mul_of_nonneg_left hnw_ge (Nat.cast_nonneg w)
      _ ≤ (n : ℝ) * ((oddBall n k u).card : ℝ) :=
          mul_le_mul_of_nonneg_left hodd_R hn_pos.le
  have hstep2 : (1 / 3 : ℝ) * (w : ℝ) * (k : ℝ) * (ball n k).card ≤
      (1 / 2 : ℝ) * (w : ℝ) * (k : ℝ) * (n.choose k : ℝ) := by
    have hbc : (1 / 3 : ℝ) * (ball n k).card ≤ (1 / 2 : ℝ) * (n.choose k : ℝ) := by linarith
    have hwk : 0 ≤ (w : ℝ) * (k : ℝ) := by positivity
    calc (1 / 3 : ℝ) * (w : ℝ) * (k : ℝ) * (ball n k).card
        = ((w : ℝ) * (k : ℝ)) * ((1 / 3 : ℝ) * (ball n k).card) := by ring
      _ ≤ ((w : ℝ) * (k : ℝ)) * ((1 / 2 : ℝ) * (n.choose k : ℝ)) :=
          mul_le_mul_of_nonneg_left hbc hwk
      _ = (1 / 2 : ℝ) * (w : ℝ) * (k : ℝ) * (n.choose k : ℝ) := by ring
  linarith

private lemma orth_ratio_regime3 {n k : ℕ} {u : Vec n}
    (hk1 : 1 ≤ k) (hkn : 4 * k ≤ n) (hd : 4 * k * (n - wt u) ≤ n) :
    ((orthBall n k u).card : ℝ) / ((ball n k).card : ℝ) ≤
      Real.exp (-((1 / 6 : ℝ) * (((n - wt u : ℕ) : ℝ) + 1) * (k : ℝ) / (n : ℝ))) := by
  apply orth_ratio_le_exp
  set w := wt u
  set d := n - w
  have hkd : 4 * (k * d) ≤ n := by linarith
  have hd_le_n : 4 * d ≤ n := by
    have : d ≤ k * d := Nat.le_mul_of_pos_left d (by omega)
    omega
  have hw_le_n : w ≤ n := by
    have : (supp u).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
    simpa [w, wt, supp] using this
  have hwn : w = n - d := by omega
  have hball_le : (2 : ℝ) * (ball n k).card ≤ (3 : ℝ) * (n.choose k : ℝ) := by
    exact_mod_cast two_mul_ball_card_le hkn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hb_pos : (0 : ℝ) < (ball n k).card := by exact_mod_cast ball_card_pos n k
  have hB : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
  by_cases hk_odd : Odd k
  · have hsub : (Finset.univ.filter fun v : Vec n => wt v = k ∧ (supp v ∩ supp u).card = k) ⊆
        oddBall n k u := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine Finset.mem_filter.mpr ⟨mem_ball_iff.mpr hv.1.le, ?_⟩
      rw [dot_eq_one_iff_odd, hv.2]
      exact hk_odd
    have hodd_ge : (n - d).choose k ≤ (oddBall n k u).card := by
      have hc := Finset.card_le_card hsub
      rw [card_layer_inter n k k (supp u) le_rfl] at hc
      change w.choose k * (n - w).choose (k - k) ≤ (oddBall n k u).card at hc
      simpa [hwn] using hc
    have hratio : (1 / 2 : ℝ) ≤ ((n - d).choose k : ℝ) / (n.choose k : ℝ) := by
      have hcr := choose_ratio_ge (N := n) (d := d) (m := k) (B := ((n - k : ℕ) : ℝ))
        hB (by omega) (by omega)
        (fun j hj => by
          have h1 : n - k ≤ n - j := by omega
          have h2 : ((n - k : ℕ) : ℝ) ≤ ((n - j : ℕ) : ℝ) := by exact_mod_cast h1
          rw [Nat.cast_sub (by omega : j ≤ n)] at h2
          exact h2)
        (by exact_mod_cast (by omega : k * d ≤ n - k))
        (by
          have : d ≤ k * d := Nat.le_mul_of_pos_left d (by omega)
          exact_mod_cast (by omega : d ≤ n - k))
      have hhalf : (k : ℝ) * (d : ℝ) / ((n - k : ℕ) : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hB (by positivity)]
        have : (2 : ℝ) * ((k : ℝ) * (d : ℝ)) ≤ ((n - k : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 * (k * d) ≤ n - k)
        linarith
      linarith
    have hc_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ n)
    have hnd_ge : (1 / 2 : ℝ) * (n.choose k : ℝ) ≤ ((n - d).choose k : ℝ) := by
      rwa [le_div_iff₀ hc_pos] at hratio
    have hodd_R : ((n - d).choose k : ℝ) ≤ (oddBall n k u).card := by exact_mod_cast hodd_ge
    have hdk_le : ((d : ℝ) + 1) * (k : ℝ) ≤ (n : ℝ) / 2 := by
      have : 2 * ((d + 1) * k) ≤ n := by
        have h1 : 4 * k * d ≤ n := hd
        have h2 : 4 * k ≤ n := hkn
        nlinarith
      have hR : (2 : ℝ) * (((d : ℝ) + 1) * (k : ℝ)) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have hthird : (1 / 3 : ℝ) ≤ ((oddBall n k u).card : ℝ) / (ball n k).card := by
      rw [div_le_div_iff₀ (by positivity) hb_pos]
      linarith
    have hle_third : (1 / 6 : ℝ) * ((d : ℝ) + 1) * (k : ℝ) / (n : ℝ) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ hn_pos (by positivity)]
      linarith
    exact hle_third.trans hthird
  · have hk_even : Even k := Nat.not_odd_iff_even.mp hk_odd
    have hk_sub_odd : Odd (k - 1) := by
      rcases hk_even with ⟨r, hr⟩
      refine ⟨r - 1, ?_⟩
      omega
    let A1 := Finset.univ.filter fun v : Vec n => wt v = k - 1 ∧ (supp v ∩ supp u).card = k - 1
    let A2 := Finset.univ.filter fun v : Vec n => wt v = k ∧ (supp v ∩ supp u).card = k - 1
    have hdisj : Disjoint A1 A2 := by
      rw [Finset.disjoint_filter]
      intro v _ h1 h2
      omega
    have hsub : A1 ∪ A2 ⊆ oddBall n k u := by
      intro v hv
      rcases Finset.mem_union.mp hv with h1 | h2
      · simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and] at h1
        refine Finset.mem_filter.mpr ⟨mem_ball_iff.mpr (by omega), ?_⟩
        rw [dot_eq_one_iff_odd, h1.2]
        exact hk_sub_odd
      · simp only [A2, Finset.mem_filter, Finset.mem_univ, true_and] at h2
        refine Finset.mem_filter.mpr ⟨mem_ball_iff.mpr h2.1.le, ?_⟩
        rw [dot_eq_one_iff_odd, h2.2]
        exact hk_sub_odd
    have hodd_ge : (d + 1) * (n - d).choose (k - 1) ≤ (oddBall n k u).card := by
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj] at hc
      have hA1 : A1.card = (n - d).choose (k - 1) := by
        rw [card_layer_inter n (k - 1) (k - 1) (supp u) le_rfl]
        change w.choose (k - 1) * (n - w).choose (k - 1 - (k - 1)) = _
        simp [hwn]
      have hA2 : A2.card = d * (n - d).choose (k - 1) := by
        rw [card_layer_inter n k (k - 1) (supp u) (Nat.sub_le k 1)]
        change w.choose (k - 1) * (n - w).choose (k - (k - 1)) = _
        have hksub : k - (k - 1) = 1 := by omega
        have hnw : n - w = d := rfl
        rw [hksub, hnw, hwn]
        simp [mul_comm]
      rw [hA1, hA2] at hc
      linarith
    have hratio : (1 / 2 : ℝ) ≤ ((n - d).choose (k - 1) : ℝ) / ((n - 1).choose (k - 1) : ℝ) := by
      by_cases hd0 : d = 0
      · rw [hd0, Nat.sub_zero]
        have hle : (n - 1).choose (k - 1) ≤ n.choose (k - 1) :=
          Nat.choose_le_choose (k - 1) (Nat.sub_le n 1)
        have hpos : (0 : ℝ) < ((n - 1).choose (k - 1) : ℝ) := by
          exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ n - 1)
        rw [le_div_iff₀ hpos]
        have hleR : ((n - 1).choose (k - 1) : ℝ) ≤ (n.choose (k - 1) : ℝ) := by exact_mod_cast hle
        linarith
      · have hcr := choose_ratio_ge (N := n - 1) (d := d - 1) (m := k - 1) (B := ((n - k : ℕ) : ℝ))
          hB (by omega) (by omega)
          (fun j hj => by
            have h1 : n - k ≤ n - 1 - j := by omega
            have h2 : ((n - k : ℕ) : ℝ) ≤ ((n - 1 - j : ℕ) : ℝ) := by exact_mod_cast h1
            rw [Nat.cast_sub (by omega : j ≤ n - 1)] at h2
            exact h2)
          (by
            have h1 : (k - 1) * (d - 1) ≤ n - k := by
              have : (k - 1) * (d - 1) ≤ k * d := Nat.mul_le_mul (Nat.sub_le k 1) (Nat.sub_le d 1)
              omega
            exact_mod_cast h1)
          (by
            have h1 : d - 1 ≤ n - k := by
              have : d ≤ k * d := Nat.le_mul_of_pos_left d (by omega)
              omega
            exact_mod_cast h1)
        have hsub_eq : n - 1 - (d - 1) = n - d := by omega
        rw [hsub_eq] at hcr
        have hhalf : ((k - 1 : ℕ) : ℝ) * ((d - 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hB (by positivity)]
          have h1 : 2 * ((k - 1) * (d - 1)) ≤ n - k := by
            have : (k - 1) * (d - 1) ≤ k * d := Nat.mul_le_mul (Nat.sub_le k 1) (Nat.sub_le d 1)
            omega
          have h2 : (2 : ℝ) * (((k - 1 : ℕ) : ℝ) * ((d - 1 : ℕ) : ℝ)) ≤ ((n - k : ℕ) : ℝ) := by
            exact_mod_cast h1
          linarith
        linarith
    have hchoose_id : (k : ℝ) * (n.choose k : ℝ) = (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) := by
      have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
      have h1 : k - 1 + 1 = k := by omega
      have h2 : n - 1 + 1 = n := by omega
      rw [h1, h2] at h
      have h' : k * n.choose k = n * (n - 1).choose (k - 1) := by linarith
      exact_mod_cast h'
    have hc_pos : (0 : ℝ) < ((n - 1).choose (k - 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ n - 1)
    have hnd_ge : (1 / 2 : ℝ) * ((n - 1).choose (k - 1) : ℝ) ≤ ((n - d).choose (k - 1) : ℝ) := by
      rwa [le_div_iff₀ hc_pos] at hratio
    have hodd_R : ((d : ℝ) + 1) * ((n - d).choose (k - 1) : ℝ) ≤ (oddBall n k u).card := by
      exact_mod_cast hodd_ge
    rw [div_le_div_iff₀ hn_pos hb_pos]
    have hstep1 : (1 / 2 : ℝ) * ((d : ℝ) + 1) * (k : ℝ) * (n.choose k : ℝ) ≤
        (n : ℝ) * ((oddBall n k u).card : ℝ) := by
      calc (1 / 2 : ℝ) * ((d : ℝ) + 1) * (k : ℝ) * (n.choose k : ℝ)
          = (1 / 2 : ℝ) * ((d : ℝ) + 1) * ((k : ℝ) * (n.choose k : ℝ)) := by ring
        _ = (1 / 2 : ℝ) * ((d : ℝ) + 1) * ((n : ℝ) * ((n - 1).choose (k - 1) : ℝ)) := by rw [hchoose_id]
        _ = (n : ℝ) * (((d : ℝ) + 1) * ((1 / 2 : ℝ) * ((n - 1).choose (k - 1) : ℝ))) := by ring
        _ ≤ (n : ℝ) * (((d : ℝ) + 1) * ((n - d).choose (k - 1) : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ hn_pos.le
            exact mul_le_mul_of_nonneg_left hnd_ge (by positivity)
        _ ≤ (n : ℝ) * ((oddBall n k u).card : ℝ) :=
            mul_le_mul_of_nonneg_left hodd_R hn_pos.le
    have hstep2 : (1 / 6 : ℝ) * ((d : ℝ) + 1) * (k : ℝ) * (ball n k).card ≤
        (1 / 2 : ℝ) * ((d : ℝ) + 1) * (k : ℝ) * (n.choose k : ℝ) := by
      have hbc : (1 / 6 : ℝ) * (ball n k).card ≤ (1 / 2 : ℝ) * (n.choose k : ℝ) := by linarith
      have hdk : 0 ≤ ((d : ℝ) + 1) * (k : ℝ) := by positivity
      calc (1 / 6 : ℝ) * ((d : ℝ) + 1) * (k : ℝ) * (ball n k).card
          = (((d : ℝ) + 1) * (k : ℝ)) * ((1 / 6 : ℝ) * (ball n k).card) := by ring
        _ ≤ (((d : ℝ) + 1) * (k : ℝ)) * ((1 / 2 : ℝ) * (n.choose k : ℝ)) :=
            mul_le_mul_of_nonneg_left hbc hdk
        _ = (1 / 2 : ℝ) * ((d : ℝ) + 1) * (k : ℝ) * (n.choose k : ℝ) := by ring
    linarith

private lemma orth_ratio_regime2 {n k : ℕ} {u : Vec n}
    (hk1 : 1 ≤ k) (hkk : 4 * k * k ≤ n)
    (hw1 : n < 4 * k * wt u) (hw2 : n < 4 * k * (n - wt u)) :
    ((orthBall n k u).card : ℝ) / ((ball n k).card : ℝ) ≤ 14 / 15 := by
  have h15 : (14 / 15 : ℝ) = 1 - 1 / 15 := by norm_num
  rw [h15]
  apply orth_ratio_le_one_sub
  set w := wt u
  have hw_le_n : w ≤ n := by
    have : (supp u).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
    simpa [w, wt, supp] using this
  have hwk : k < w := by
    by_contra h
    have hle : w ≤ k := Nat.le_of_not_lt h
    have : 4 * k * w ≤ 4 * k * k := Nat.mul_le_mul_left (4 * k) hle
    omega
  have hnwk : k < n - w := by
    by_contra h
    have hle : n - w ≤ k := Nat.le_of_not_lt h
    have : 4 * k * (n - w) ≤ 4 * k * k := Nat.mul_le_mul_left (4 * k) hle
    omega
  have hkn : 4 * k ≤ n := by
    have : 4 * k * 1 ≤ 4 * k * k := Nat.mul_le_mul_left (4 * k) hk1
    omega
  let p : ℕ → ℝ := fun a => ((w.choose a * (n - w).choose (k - a) : ℕ) : ℝ)
  have hp_nonneg : ∀ a, 0 ≤ p a := fun a => Nat.cast_nonneg _
  have hp_sum : ∑ a ∈ Finset.range (k + 1), p a = (n.choose k : ℝ) := by
    have hv : ∑ a ∈ Finset.range (k + 1), w.choose a * (n - w).choose (k - a) = n.choose k := by
      have hadd : w + (n - w) = n := by omega
      have h := Nat.add_choose_eq w (n - w) k
      rw [hadd, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => w.choose i * (n - w).choose j)] at h
      exact h.symm
    dsimp only [p]
    rw [← Nat.cast_sum, hv]
  have hodd_ge : ∑ a ∈ (Finset.range (k + 1)).filter Odd, p a ≤ (oddBall n k u).card := by
    let Sodd := (Finset.range (k + 1)).filter Odd
    have hsub : (Sodd.biUnion fun a =>
        Finset.univ.filter fun v : Vec n => wt v = k ∧ (supp v ∩ supp u).card = a) ⊆
        oddBall n k u := by
      intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨a, ha, hv'⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv'
      refine Finset.mem_filter.mpr ⟨mem_ball_iff.mpr hv'.1.le, ?_⟩
      rw [dot_eq_one_iff_odd, hv'.2]
      exact (Finset.mem_filter.mp ha).2
    have hdisj : (Sodd : Set ℕ).PairwiseDisjoint (fun a =>
        Finset.univ.filter fun v : Vec n => wt v = k ∧ (supp v ∩ supp u).card = a) := by
      intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_filter]
      intro v _ h1 h2
      exact hab (h1.2.symm.trans h2.2)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj] at hc
    have hsum_nat : ∑ a ∈ Sodd, w.choose a * (n - w).choose (k - a) ≤ (oddBall n k u).card := by
      refine le_trans (le_of_eq ?_) hc
      apply Finset.sum_congr rfl
      intro a ha
      have hak : a ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
      exact (card_layer_inter n k a (supp u) hak).symm
    dsimp only [p]
    rw [← Nat.cast_sum]
    exact_mod_cast hsum_nat
  have hstep_id : ∀ a < k,
      p (a + 1) * ((a + 1 : ℕ) : ℝ) * ((n - w - k + a + 1 : ℕ) : ℝ) =
      p a * ((w - a : ℕ) : ℝ) * ((k - a : ℕ) : ℝ) := by
    intro a ha
    have h1 : w.choose (a + 1) * (a + 1) = w.choose a * (w - a) :=
      Nat.choose_succ_right_eq w a
    have h2 : (n - w).choose (k - a) * (k - a) =
        (n - w).choose (k - (a + 1)) * (n - w - k + a + 1) := by
      have h := Nat.choose_succ_right_eq (n - w) (k - (a + 1))
      have heq1 : k - (a + 1) + 1 = k - a := by omega
      have heq2 : n - w - (k - (a + 1)) = n - w - k + a + 1 := by omega
      rw [heq1, heq2] at h
      exact h
    have hnat : w.choose (a + 1) * (n - w).choose (k - (a + 1)) * (a + 1) * (n - w - k + a + 1) =
        w.choose a * (n - w).choose (k - a) * (w - a) * (k - a) := by
      calc w.choose (a + 1) * (n - w).choose (k - (a + 1)) * (a + 1) * (n - w - k + a + 1)
          = (w.choose (a + 1) * (a + 1)) * ((n - w).choose (k - (a + 1)) * (n - w - k + a + 1)) := by ring
        _ = (w.choose a * (w - a)) * ((n - w).choose (k - a) * (k - a)) := by rw [h1, h2]
        _ = w.choose a * (n - w).choose (k - a) * (w - a) * (k - a) := by ring
    have hR : ((w.choose (a + 1) * (n - w).choose (k - (a + 1)) : ℕ) : ℝ) *
        ((a + 1 : ℕ) : ℝ) * ((n - w - k + a + 1 : ℕ) : ℝ) =
        ((w.choose a * (n - w).choose (k - a) : ℕ) : ℝ) * ((w - a : ℕ) : ℝ) * ((k - a : ℕ) : ℝ) := by
      exact_mod_cast hnat
    exact hR
  -- Find mode m as the largest a ≤ k such that ∀ j < a, (j+1)*(n-w-k+j+1) ≤ (w-j)*(k-j)
  let cond : ℕ → Prop := fun a => (a + 1) * (n - w - k + a + 1) ≤ (w - a) * (k - a)
  have hcond_anti : ∀ a b, a ≤ b → b < k → cond b → cond a := by
    intro a b hab hbk hb
    have h1 : a + 1 ≤ b + 1 := by omega
    have h2 : n - w - k + a + 1 ≤ n - w - k + b + 1 := by omega
    have h3 : w - b ≤ w - a := by omega
    have h4 : k - b ≤ k - a := by omega
    exact le_trans (Nat.mul_le_mul h1 h2) (hb.trans (Nat.mul_le_mul h3 h4))
  let good := (Finset.range k).filter cond
  let m : ℕ := if h : good.Nonempty then good.max' h + 1 else 0
  have hmk : m ≤ k := by
    dsimp [m]
    split_ifs with h
    · have hm' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem good h)).1
      omega
    · omega
  have hinc : ∀ a < m, p a ≤ p (a + 1) := by
    intro a ham
    have ha_cond : cond a := by
      dsimp [m] at ham
      split_ifs at ham with h
      · have hmax := Finset.mem_filter.mp (Finset.max'_mem good h)
        have hmax_lt : good.max' h < k := Finset.mem_range.mp hmax.1
        exact hcond_anti a (good.max' h) (by omega) hmax_lt hmax.2
      · omega
    have hak : a < k := by omega
    have hid := hstep_id a hak
    have hpos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) * ((n - w - k + a + 1 : ℕ) : ℝ) := by
      have : 0 < (a + 1) * (n - w - k + a + 1) := by positivity
      exact_mod_cast this
    have hle : ((a + 1 : ℕ) : ℝ) * ((n - w - k + a + 1 : ℕ) : ℝ) ≤
        ((w - a : ℕ) : ℝ) * ((k - a : ℕ) : ℝ) := by
      exact_mod_cast ha_cond
    have hmul : p a * (((a + 1 : ℕ) : ℝ) * ((n - w - k + a + 1 : ℕ) : ℝ)) ≤
        p (a + 1) * (((a + 1 : ℕ) : ℝ) * ((n - w - k + a + 1 : ℕ) : ℝ)) := by
      calc p a * (((a + 1 : ℕ) : ℝ) * ((n - w - k + a + 1 : ℕ) : ℝ))
          ≤ p a * (((w - a : ℕ) : ℝ) * ((k - a : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hle (hp_nonneg a)
        _ = p (a + 1) * (((a + 1 : ℕ) : ℝ) * ((n - w - k + a + 1 : ℕ) : ℝ)) := by linarith
    exact le_of_mul_le_mul_right hmul hpos
  have hdec : ∀ a, m ≤ a → a < k → p (a + 1) ≤ p a := by
    intro a hma hak
    have hnot_cond : ¬ cond a := by
      intro hca
      have hmem : a ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hak, hca⟩
      have hne : good.Nonempty := ⟨a, hmem⟩
      have hle_max : a ≤ good.max' hne := Finset.le_max' good a hmem
      dsimp [m] at hma
      rw [dif_pos hne] at hma
      omega
    have hid := hstep_id a hak
    have hpos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) * ((n - w - k + a + 1 : ℕ) : ℝ) := by
      have : 0 < (a + 1) * (n - w - k + a + 1) := by positivity
      exact_mod_cast this
    have hlt : ((w - a : ℕ) : ℝ) * ((k - a : ℕ) : ℝ) ≤
        ((a + 1 : ℕ) : ℝ) * ((n - w - k + a + 1 : ℕ) : ℝ) := by
      have : (w - a) * (k - a) < (a + 1) * (n - w - k + a + 1) := Nat.lt_of_not_ge hnot_cond
      exact_mod_cast this.le
    have hmul : p (a + 1) * (((a + 1 : ℕ) : ℝ) * ((n - w - k + a + 1 : ℕ) : ℝ)) ≤
        p a * (((a + 1 : ℕ) : ℝ) * ((n - w - k + a + 1 : ℕ) : ℝ)) := by
      calc p (a + 1) * (((a + 1 : ℕ) : ℝ) * ((n - w - k + a + 1 : ℕ) : ℝ))
          = p a * (((w - a : ℕ) : ℝ) * ((k - a : ℕ) : ℝ)) := by linarith
        _ ≤ p a * (((a + 1 : ℕ) : ℝ) * ((n - w - k + a + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hlt (hp_nonneg a)
    exact le_of_mul_le_mul_right hmul hpos
  -- Bound p m ≤ (4/5) * (n.choose k)
  have hpm_le : 5 * p m ≤ 4 * (n.choose k : ℝ) := by
    have hpair_le : ∀ a b, a ≤ k → b ≤ k → a ≠ b → p a + p b ≤ (n.choose k : ℝ) := by
      intro a b ha hb hab
      rw [← hp_sum]
      have hsub : ({a, b} : Finset ℕ) ⊆ Finset.range (k + 1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
      calc p a + p b = ∑ x ∈ ({a, b} : Finset ℕ), p x := by
            rw [Finset.sum_pair hab]
        _ ≤ ∑ x ∈ Finset.range (k + 1), p x :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hp_nonneg x)
    by_cases hm0 : m = 0
    · rw [hm0]
      have hid := hstep_id 0 hk1
      have h4 : p 0 ≤ 4 * p 1 := by
        have hnw : n - w - k + 0 + 1 ≤ n := by omega
        have hwk_gt : ((n - w - k + 0 + 1 : ℕ) : ℝ) ≤ 4 * ((w - 0 : ℕ) : ℝ) * ((k - 0 : ℕ) : ℝ) := by
          have : n - w - k + 0 + 1 ≤ 4 * (w - 0) * (k - 0) := by
            simp only [Nat.sub_zero]; nlinarith
          exact_mod_cast this
        have hpos : (0 : ℝ) < ((n - w - k + 0 + 1 : ℕ) : ℝ) := by
          have : 0 < n - w - k + 0 + 1 := by omega
          exact_mod_cast this
        have h1 : p 0 * ((n - w - k + 0 + 1 : ℕ) : ℝ) ≤
            4 * p 1 * ((n - w - k + 0 + 1 : ℕ) : ℝ) := by
          have h1' : ((0 + 1 : ℕ) : ℝ) = 1 := by norm_num
          rw [h1', mul_one] at hid
          calc p 0 * ((n - w - k + 0 + 1 : ℕ) : ℝ)
              ≤ p 0 * (4 * ((w - 0 : ℕ) : ℝ) * ((k - 0 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hwk_gt (hp_nonneg 0)
            _ = 4 * (p 0 * ((w - 0 : ℕ) : ℝ) * ((k - 0 : ℕ) : ℝ)) := by ring
            _ = 4 * (p 1 * ((n - w - k + 0 + 1 : ℕ) : ℝ)) := by rw [← hid]
            _ = 4 * p 1 * ((n - w - k + 0 + 1 : ℕ) : ℝ) := by ring
        exact le_of_mul_le_mul_right h1 hpos
      have hsum2 := hpair_le 0 1 (by omega) hk1 (by omega)
      linarith
    · by_cases hmk_eq : m = k
      · rw [hmk_eq]
        have hid := hstep_id (k - 1) (by omega)
        have h4 : p k ≤ 4 * p (k - 1) := by
          have heq1 : k - 1 + 1 = k := by omega
          have heq2 : n - w - k + (k - 1) + 1 = n - w := by omega
          have heq3 : k - (k - 1) = 1 := by omega
          rw [heq1, heq2, heq3] at hid
          have hle : ((w - (k - 1) : ℕ) : ℝ) ≤ 4 * (k : ℝ) * ((n - w : ℕ) : ℝ) := by
            have : w - (k - 1) ≤ 4 * k * (n - w) := by omega
            exact_mod_cast this
          have hpos : (0 : ℝ) < (k : ℝ) * ((n - w : ℕ) : ℝ) := by
            have : 0 < k * (n - w) := Nat.mul_pos (by omega) (by omega)
            exact_mod_cast this
          have h1 : p k * ((k : ℝ) * ((n - w : ℕ) : ℝ)) ≤
              4 * p (k - 1) * ((k : ℝ) * ((n - w : ℕ) : ℝ)) := by
            calc p k * ((k : ℝ) * ((n - w : ℕ) : ℝ))
                = p (k - 1) * ((w - (k - 1) : ℕ) : ℝ) * ((1 : ℕ) : ℝ) := by linarith
              _ = p (k - 1) * ((w - (k - 1) : ℕ) : ℝ) := by norm_num
              _ ≤ p (k - 1) * (4 * (k : ℝ) * ((n - w : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_left hle (hp_nonneg (k - 1))
              _ = 4 * p (k - 1) * ((k : ℝ) * ((n - w : ℕ) : ℝ)) := by ring
          exact le_of_mul_le_mul_right h1 hpos
        have hsum2 := hpair_le (k - 1) k (by omega) le_rfl (by omega)
        linarith
      · have hm1 : 1 ≤ m := by omega
        have hmlt : m < k := by omega
        have hid1 := hstep_id (m - 1) (by omega)
        have hid2 := hstep_id m hmlt
        have heq1 : m - 1 + 1 = m := by omega
        have heq2 : n - w - k + (m - 1) + 1 = n - w - k + m := by omega
        rw [heq1, heq2] at hid1
        let A : ℝ := (m : ℝ)
        let B : ℝ := ((n - w - k + m : ℕ) : ℝ)
        let C : ℝ := ((w - m : ℕ) : ℝ)
        let D : ℝ := ((k - m : ℕ) : ℝ)
        have hA : 1 ≤ A := by dsimp only [A]; exact_mod_cast hm1
        have hB : 1 ≤ B := by dsimp only [B]; exact_mod_cast (by omega : 1 ≤ n - w - k + m)
        have hC : 1 ≤ C := by dsimp only [C]; exact_mod_cast (by omega : 1 ≤ w - m)
        have hD : 1 ≤ D := by dsimp only [D]; exact_mod_cast (by omega : 1 ≤ k - m)
        have hA1 : ((m + 1 : ℕ) : ℝ) = A + 1 := by push_cast [A]; rfl
        have hB1 : ((n - w - k + m + 1 : ℕ) : ℝ) = B + 1 := by push_cast [B]; rfl
        have hC1 : ((w - (m - 1) : ℕ) : ℝ) = C + 1 := by
          have : w - (m - 1) = (w - m) + 1 := by omega
          rw [this]; push_cast [C]; rfl
        have hD1 : ((k - (m - 1) : ℕ) : ℝ) = D + 1 := by
          have : k - (m - 1) = (k - m) + 1 := by omega
          rw [this]; push_cast [D]; rfl
        have hprod_eq : p (m - 1) * p (m + 1) * ((A + 1) * (B + 1) * (C + 1) * (D + 1)) =
            p m * p m * (A * B * C * D) := by
          have h1' : p m * A * B = p (m - 1) * (C + 1) * (D + 1) := by
            rw [hC1, hD1] at hid1; exact hid1
          have h2' : p (m + 1) * (A + 1) * (B + 1) = p m * C * D := by
            rw [hA1, hB1] at hid2; exact hid2
          calc p (m - 1) * p (m + 1) * ((A + 1) * (B + 1) * (C + 1) * (D + 1))
              = (p (m - 1) * (C + 1) * (D + 1)) * (p (m + 1) * (A + 1) * (B + 1)) := by ring
            _ = (p m * A * B) * (p m * C * D) := by rw [← h1', h2']
            _ = p m * p m * (A * B * C * D) := by ring
        have h16 : (A + 1) * (B + 1) * (C + 1) * (D + 1) ≤ 16 * (A * B * C * D) := by
          have h1 : A + 1 ≤ 2 * A := by linarith
          have h2 : B + 1 ≤ 2 * B := by linarith
          have h3 : C + 1 ≤ 2 * C := by linarith
          have h4 : D + 1 ≤ 2 * D := by linarith
          have h12 : (A + 1) * (B + 1) ≤ (2 * A) * (2 * B) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
          have h34 : (C + 1) * (D + 1) ≤ (2 * C) * (2 * D) :=
            mul_le_mul h3 h4 (by positivity) (by positivity)
          have h1234 : ((A + 1) * (B + 1)) * ((C + 1) * (D + 1)) ≤
              ((2 * A) * (2 * B)) * ((2 * C) * (2 * D)) :=
            mul_le_mul h12 h34 (by positivity) (by positivity)
          linarith
        have hABCD_pos : 0 < A * B * C * D := by positivity
        have hpm_sq : p m * p m ≤ 16 * (p (m - 1) * p (m + 1)) := by
          have hmul : p m * p m * (A * B * C * D) ≤
              16 * (p (m - 1) * p (m + 1)) * (A * B * C * D) := by
            rw [← hprod_eq]
            calc p (m - 1) * p (m + 1) * ((A + 1) * (B + 1) * (C + 1) * (D + 1))
                ≤ p (m - 1) * p (m + 1) * (16 * (A * B * C * D)) :=
                  mul_le_mul_of_nonneg_left h16 (mul_nonneg (hp_nonneg _) (hp_nonneg _))
              _ = 16 * (p (m - 1) * p (m + 1)) * (A * B * C * D) := by ring
          exact le_of_mul_le_mul_right hmul hABCD_pos
        have hmax : p m ≤ 4 * p (m - 1) ∨ p m ≤ 4 * p (m + 1) := by
          by_contra hnot
          push Not at hnot
          have h1 : 0 ≤ 4 * p (m - 1) := by linarith [hp_nonneg (m - 1)]
          have h2 : 0 ≤ 4 * p (m + 1) := by linarith [hp_nonneg (m + 1)]
          have hmul : (4 * p (m - 1)) * (4 * p (m + 1)) < p m * p m :=
            mul_lt_mul'' hnot.1 hnot.2 h1 h2
          linarith
        rcases hmax with hleft | hright
        · have hsum2 := hpair_le (m - 1) m (by omega) hmk (by omega)
          linarith
        · have hsum2 := hpair_le m (m + 1) hmk (by omega) (by omega)
          linarith
  have huni := unimodal_odd_sum hmk hp_nonneg hinc hdec
  rw [hp_sum] at huni
  have hball_le : (2 : ℝ) * (ball n k).card ≤ (3 : ℝ) * (n.choose k : ℝ) := by
    exact_mod_cast two_mul_ball_card_le hkn
  have hb_pos : (0 : ℝ) < (ball n k).card := by exact_mod_cast ball_card_pos n k
  rw [div_le_div_iff₀ (by positivity) hb_pos]
  linarith

/-! ### Section 5: Tail sum, upper bound, and main theorem -/

private lemma choose_le_pow_self (n w : ℕ) : n.choose w ≤ n ^ w := by
  have h1 : n.descFactorial w = w.factorial * n.choose w := Nat.descFactorial_eq_factorial_mul_choose n w
  have h2 : n.descFactorial w ≤ n ^ w := Nat.descFactorial_le_pow n w
  have h3 : 1 ≤ w.factorial := Nat.factorial_pos w
  nlinarith

private lemma geom_sum_half_le_two (m : ℕ) : ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
  have heq : ((1 / 2 : ℝ) ^ m - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ m := by ring
  linarith

private lemma inv_one_sub_exp_neg_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (1 - Real.exp (-x))⁻¹ ≤ 2 / x := by
  have hexp : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hneg : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) hexp
  have hsub : x / 2 ≤ 1 - Real.exp (-x) := by
    have h1 : x / (1 + x) = 1 - (1 + x)⁻¹ := by
      field_simp [show (1 + x : ℝ) ≠ 0 by linarith]
      ring
    have h2 : x / 2 ≤ x / (1 + x) :=
      div_le_div_of_nonneg_left hx0.le (by linarith) (by linarith)
    linarith
  have hsub_pos : 0 < 1 - Real.exp (-x) := lt_of_lt_of_le (by positivity) hsub
  rw [inv_eq_one_div, div_le_div_iff₀ hsub_pos hx0]
  linarith

private lemma tsum_ofReal_le_of_le_geom3 {f : ℕ → ℝ} {A1 A2 A3 r1 r2 r3 : ℝ}
    (hf_nonneg : ∀ s, 0 ≤ f s)
    (_hA1 : 0 ≤ A1) (_hA2 : 0 ≤ A2) (_hA3 : 0 ≤ A3)
    (hr1 : 0 ≤ r1) (hr1' : r1 < 1)
    (hr2 : 0 ≤ r2) (hr2' : r2 < 1)
    (hr3 : 0 ≤ r3) (hr3' : r3 < 1)
    (hle : ∀ s, f s ≤ A1 * r1 ^ s + A2 * r2 ^ s + A3 * r3 ^ s) :
    ∑' s : ℕ, ENNReal.ofReal (f s) ≤
      ENNReal.ofReal (A1 * (1 - r1)⁻¹ + A2 * (1 - r2)⁻¹ + A3 * (1 - r3)⁻¹) := by
  let g : ℕ → ℝ := fun s => A1 * r1 ^ s + A2 * r2 ^ s + A3 * r3 ^ s
  have hg1 : HasSum (fun s => A1 * r1 ^ s) (A1 * (1 - r1)⁻¹) :=
    (hasSum_geometric_of_lt_one hr1 hr1').mul_left A1
  have hg2 : HasSum (fun s => A2 * r2 ^ s) (A2 * (1 - r2)⁻¹) :=
    (hasSum_geometric_of_lt_one hr2 hr2').mul_left A2
  have hg3 : HasSum (fun s => A3 * r3 ^ s) (A3 * (1 - r3)⁻¹) :=
    (hasSum_geometric_of_lt_one hr3 hr3').mul_left A3
  have hg : HasSum g (A1 * (1 - r1)⁻¹ + A2 * (1 - r2)⁻¹ + A3 * (1 - r3)⁻¹) :=
    (hg1.add hg2).add hg3
  have hsum_f : Summable f := Summable.of_nonneg_of_le hf_nonneg hle hg.summable
  calc ∑' s : ℕ, ENNReal.ofReal (f s)
      = ENNReal.ofReal (∑' s : ℕ, f s) := (ENNReal.ofReal_tsum_of_nonneg hf_nonneg hsum_f).symm
    _ ≤ ENNReal.ofReal (∑' s : ℕ, g s) :=
        ENNReal.ofReal_le_ofReal (hsum_f.tsum_le_tsum hle hg.summable)
    _ = ENNReal.ofReal (A1 * (1 - r1)⁻¹ + A2 * (1 - r2)⁻¹ + A3 * (1 - r3)⁻¹) := by
        rw [hg.tsum_eq]

private noncomputable def setU1 (n k : ℕ) : Finset (Vec n) :=
  (Finset.univ.erase (0 : Vec n)).filter fun u => 4 * k * wt u ≤ n

private noncomputable def setU3 (n k : ℕ) : Finset (Vec n) :=
  (Finset.univ.erase (0 : Vec n)).filter fun u => 4 * k * (n - wt u) ≤ n

private noncomputable def setU2 (n k : ℕ) : Finset (Vec n) :=
  (Finset.univ.erase (0 : Vec n)).filter fun u => n < 4 * k * wt u ∧ n < 4 * k * (n - wt u)

private lemma sum_U1_le {n k T s : ℕ} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hn2 : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : 4 * k ≤ n)
    (hk_log : c₁ * Real.log (n : ℝ) ≤ (k : ℝ))
    (hT_bound : (18 / c₁) * (n : ℝ) ≤ (T : ℝ)) :
    ∑ u ∈ setU1 n k,
        ((orthBall n k u).card / ((ball n k).card : ℝ)) ^ (T + s) ≤
      (2 / (n : ℝ) ^ 2) * (Real.exp (-(1 / (3 * (n : ℝ))))) ^ s := by
  let U1 := setU1 n k
  let term : Vec n → ℝ := fun u => ((orthBall n k u).card / ((ball n k).card : ℝ)) ^ (T + s)
  let r1 : ℝ := Real.exp (-(1 / (3 * (n : ℝ))))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hfib := Finset.sum_fiberwise_of_maps_to (s := U1) (t := Finset.Icc 1 n) (g := wt)
    (f := term) (fun u hu => by
      have hu0 : u ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hu).1).1
      have hw1 : 1 ≤ wt u := by
        by_contra h0
        have hw0 : wt u = 0 := by omega
        apply hu0
        ext i
        by_contra hi
        have : i ∈ supp u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        have hpos : 0 < wt u := Finset.card_pos.mpr ⟨i, this⟩
        omega
      have hwn : wt u ≤ n := by
        have : (supp u).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        simpa [wt, supp] using this
      exact Finset.mem_Icc.mpr ⟨hw1, hwn⟩)
  change ∑ u ∈ U1, term u ≤ (2 / (n : ℝ) ^ 2) * r1 ^ s
  rw [← hfib]
  have hlayer_le : ∀ w ∈ Finset.Icc 1 n,
      ∑ u ∈ U1.filter (fun u => wt u = w), term u ≤
        ((1 / (n : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (w - 1)) * r1 ^ s := by
    intro w hw
    obtain ⟨hw1, _⟩ := Finset.mem_Icc.mp hw
    have hu_bound : ∀ u ∈ U1.filter (fun u => wt u = w),
        term u ≤ Real.exp (-3 * (w : ℝ) * Real.log (n : ℝ)) * r1 ^ s := by
      intro u hu
      obtain ⟨hu1, hwu⟩ := Finset.mem_filter.mp hu
      have h4kw : 4 * k * wt u ≤ n := (Finset.mem_filter.mp hu1).2
      have hr := orth_ratio_regime1 hk1 hkn (hwu ▸ hw1) h4kw
      rw [hwu] at hr
      have hpow : term u ≤ (Real.exp (-((1 / 3 : ℝ) * (w : ℝ) * (k : ℝ) / (n : ℝ)))) ^ (T + s) :=
        pow_le_pow_left₀ (by positivity) hr (T + s)
      rw [← Real.exp_nat_mul] at hpow
      refine hpow.trans ?_
      rw [show r1 ^ s = Real.exp (-(s : ℝ) / (3 * (n : ℝ))) by
        dsimp [r1]; rw [← Real.exp_nat_mul]; ring_nf]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hkT : 18 * (n : ℝ) * Real.log (n : ℝ) ≤ (k : ℝ) * (T : ℝ) := by
        have h1 : (c₁ * Real.log (n : ℝ)) * ((18 / c₁) * (n : ℝ)) ≤ (k : ℝ) * (T : ℝ) :=
          mul_le_mul hk_log hT_bound (by positivity) (by positivity)
        have h2 : (c₁ * Real.log (n : ℝ)) * ((18 / c₁) * (n : ℝ)) =
            18 * (n : ℝ) * Real.log (n : ℝ) := by field_simp [hc₁.ne']
        linarith
      have hw1R : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw1
      have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hT_part : (w : ℝ) * (k : ℝ) * (T : ℝ) / (3 * (n : ℝ)) ≥ 3 * (w : ℝ) * Real.log (n : ℝ) := by
        rw [ge_iff_le, le_div_iff₀ (by positivity)]
        have hmul : (w : ℝ) * (18 * (n : ℝ) * Real.log (n : ℝ)) ≤ (w : ℝ) * ((k : ℝ) * (T : ℝ)) :=
          mul_le_mul_of_nonneg_left hkT (by positivity)
        have hnn : 0 ≤ (w : ℝ) * (n : ℝ) * Real.log (n : ℝ) := by positivity
        linarith
      have hs_part : (s : ℝ) / (3 * (n : ℝ)) ≤ (w : ℝ) * (k : ℝ) * (s : ℝ) / (3 * (n : ℝ)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hwk1 : (1 : ℝ) ≤ (w : ℝ) * (k : ℝ) := by nlinarith
        nlinarith [Nat.cast_nonneg (α := ℝ) s]
      push_cast
      have hexp : ((T : ℝ) + (s : ℝ)) * -((1 / 3 : ℝ) * (w : ℝ) * (k : ℝ) / (n : ℝ)) =
          -((w : ℝ) * (k : ℝ) * (T : ℝ) / (3 * (n : ℝ))) -
          ((w : ℝ) * (k : ℝ) * (s : ℝ) / (3 * (n : ℝ))) := by ring
      rw [hexp, neg_div]
      linarith
    calc ∑ u ∈ U1.filter (fun u => wt u = w), term u
        ≤ ∑ _u ∈ U1.filter (fun u => wt u = w),
            (Real.exp (-3 * (w : ℝ) * Real.log (n : ℝ)) * r1 ^ s) :=
          Finset.sum_le_sum hu_bound
      _ = ((U1.filter (fun u => wt u = w)).card : ℝ) *
            (Real.exp (-3 * (w : ℝ) * Real.log (n : ℝ)) * r1 ^ s) := by simp
      _ ≤ ((n : ℝ) ^ w) * (Real.exp (-3 * (w : ℝ) * Real.log (n : ℝ)) * r1 ^ s) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hcard : (U1.filter (fun u => wt u = w)).card ≤ n.choose w := by
            rw [← card_layer n w]
            exact Finset.card_le_card (fun u hu =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
          exact_mod_cast hcard.trans (choose_le_pow_self n w)
      _ = ((n : ℝ) ^ w * Real.exp (-3 * (w : ℝ) * Real.log (n : ℝ))) * r1 ^ s := by ring
      _ ≤ ((1 / (n : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (w - 1)) * r1 ^ s := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hpow_exp : (n : ℝ) ^ w = Real.exp ((w : ℝ) * Real.log (n : ℝ)) := by
            rw [Real.exp_nat_mul, Real.exp_log hn_pos]
          rw [hpow_exp, ← Real.exp_add]
          have hexp_eq : (w : ℝ) * Real.log (n : ℝ) + -3 * (w : ℝ) * Real.log (n : ℝ) =
              (w : ℕ) * (-2 * Real.log (n : ℝ)) := by ring
          rw [hexp_eq, Real.exp_nat_mul]
          have hbase : Real.exp (-2 * Real.log (n : ℝ)) = 1 / (n : ℝ) ^ 2 := by
            rw [show (-2 : ℝ) * Real.log (n : ℝ) = -(((2 : ℕ) : ℝ) * Real.log (n : ℝ)) by norm_num,
              Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos, one_div]
          rw [hbase]
          have hw_eq : w = (w - 1) + 1 := by omega
          conv_lhs => rw [hw_eq, pow_succ']
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply pow_le_pow_left₀ (by positivity)
          have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  calc ∑ w ∈ Finset.Icc 1 n, ∑ u ∈ U1.filter (fun u => wt u = w), term u
      ≤ ∑ w ∈ Finset.Icc 1 n, ((1 / (n : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (w - 1)) * r1 ^ s :=
        Finset.sum_le_sum hlayer_le
    _ = (1 / (n : ℝ) ^ 2) * (∑ w ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ (w - 1)) * r1 ^ s := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ (1 / (n : ℝ) ^ 2) * 2 * r1 ^ s := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hshift : ∑ w ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ (w - 1) =
            ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j := by
          apply Finset.sum_bij (fun w _ => w - 1)
          · intro w hw; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hw; exact Finset.mem_range.mpr (by omega)
          · intro w₁ hw₁ w₂ hw₂ h
            obtain ⟨h1, _⟩ := Finset.mem_Icc.mp hw₁
            obtain ⟨h2, _⟩ := Finset.mem_Icc.mp hw₂
            omega
          · intro j hj
            have hj' := Finset.mem_range.mp hj
            exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro _ _; rfl
        rw [hshift]
        exact geom_sum_half_le_two n
    _ = (2 / (n : ℝ) ^ 2) * r1 ^ s := by ring

private lemma sum_U3_le {n k T s : ℕ} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hn2 : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : 4 * k ≤ n)
    (hk_log : c₁ * Real.log (n : ℝ) ≤ (k : ℝ))
    (hT_bound : (18 / c₁) * (n : ℝ) ≤ (T : ℝ)) :
    ∑ u ∈ setU3 n k,
        ((orthBall n k u).card / ((ball n k).card : ℝ)) ^ (T + s) ≤
      (2 / (n : ℝ) ^ 2) * (Real.exp (-(1 / (6 * (n : ℝ))))) ^ s := by
  let U3 := setU3 n k
  let term : Vec n → ℝ := fun u => ((orthBall n k u).card / ((ball n k).card : ℝ)) ^ (T + s)
  let r3 : ℝ := Real.exp (-(1 / (6 * (n : ℝ))))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hfib := Finset.sum_fiberwise_of_maps_to (s := U3) (t := Finset.range (n + 1))
    (g := fun u => n - wt u) (f := term) (fun u _ => Finset.mem_range.mpr (by omega))
  change ∑ u ∈ U3, term u ≤ (2 / (n : ℝ) ^ 2) * r3 ^ s
  rw [← hfib]
  have hlayer_le : ∀ d ∈ Finset.range (n + 1),
      ∑ u ∈ U3.filter (fun u => n - wt u = d), term u ≤
        ((1 / (n : ℝ) ^ 2) * (1 / 2 : ℝ) ^ d) * r3 ^ s := by
    intro d hd
    have hdn : d ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hd)
    have hu_bound : ∀ u ∈ U3.filter (fun u => n - wt u = d),
        term u ≤ Real.exp (-3 * ((d : ℝ) + 1) * Real.log (n : ℝ)) * r3 ^ s := by
      intro u hu
      obtain ⟨hu3, hdu⟩ := Finset.mem_filter.mp hu
      have h4kd : 4 * k * (n - wt u) ≤ n := (Finset.mem_filter.mp hu3).2
      have hr := orth_ratio_regime3 hk1 hkn h4kd
      rw [hdu] at hr
      have hpow : term u ≤
          (Real.exp (-((1 / 6 : ℝ) * ((d : ℝ) + 1) * (k : ℝ) / (n : ℝ)))) ^ (T + s) :=
        pow_le_pow_left₀ (by positivity) hr (T + s)
      rw [← Real.exp_nat_mul] at hpow
      refine hpow.trans ?_
      rw [show r3 ^ s = Real.exp (-(s : ℝ) / (6 * (n : ℝ))) by
        dsimp [r3]; rw [← Real.exp_nat_mul]; ring_nf]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hkT : 18 * (n : ℝ) * Real.log (n : ℝ) ≤ (k : ℝ) * (T : ℝ) := by
        have h1 : (c₁ * Real.log (n : ℝ)) * ((18 / c₁) * (n : ℝ)) ≤ (k : ℝ) * (T : ℝ) :=
          mul_le_mul hk_log hT_bound (by positivity) (by positivity)
        have h2 : (c₁ * Real.log (n : ℝ)) * ((18 / c₁) * (n : ℝ)) =
            18 * (n : ℝ) * Real.log (n : ℝ) := by field_simp [hc₁.ne']
        linarith
      have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hT_part : ((d : ℝ) + 1) * (k : ℝ) * (T : ℝ) / (6 * (n : ℝ)) ≥
          3 * ((d : ℝ) + 1) * Real.log (n : ℝ) := by
        rw [ge_iff_le, le_div_iff₀ (by positivity)]
        have : ((d : ℝ) + 1) * (18 * (n : ℝ) * Real.log (n : ℝ)) ≤
            ((d : ℝ) + 1) * ((k : ℝ) * (T : ℝ)) :=
          mul_le_mul_of_nonneg_left hkT (by positivity)
        linarith
      have hs_part : (s : ℝ) / (6 * (n : ℝ)) ≤ ((d : ℝ) + 1) * (k : ℝ) * (s : ℝ) / (6 * (n : ℝ)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hdk1 : (1 : ℝ) ≤ ((d : ℝ) + 1) * (k : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
        nlinarith [Nat.cast_nonneg (α := ℝ) s]
      push_cast
      have hexp : ((T : ℝ) + (s : ℝ)) * -((1 / 6 : ℝ) * ((d : ℝ) + 1) * (k : ℝ) / (n : ℝ)) =
          -(((d : ℝ) + 1) * (k : ℝ) * (T : ℝ) / (6 * (n : ℝ))) -
          (((d : ℝ) + 1) * (k : ℝ) * (s : ℝ) / (6 * (n : ℝ))) := by ring
      rw [hexp, neg_div]
      linarith
    calc ∑ u ∈ U3.filter (fun u => n - wt u = d), term u
        ≤ ∑ _u ∈ U3.filter (fun u => n - wt u = d),
            (Real.exp (-3 * ((d : ℝ) + 1) * Real.log (n : ℝ)) * r3 ^ s) :=
          Finset.sum_le_sum hu_bound
      _ = ((U3.filter (fun u => n - wt u = d)).card : ℝ) *
            (Real.exp (-3 * ((d : ℝ) + 1) * Real.log (n : ℝ)) * r3 ^ s) := by simp
      _ ≤ ((n : ℝ) ^ d) * (Real.exp (-3 * ((d : ℝ) + 1) * Real.log (n : ℝ)) * r3 ^ s) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hcard : (U3.filter (fun u => n - wt u = d)).card ≤ n.choose d := by
            rw [← Nat.choose_symm hdn, ← card_layer n (n - d)]
            apply Finset.card_le_card
            intro u hu
            have hdu : n - wt u = d := (Finset.mem_filter.mp hu).2
            have hwn : wt u ≤ n := by
              have : (supp u).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
              simpa [wt, supp] using this
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          exact_mod_cast hcard.trans (choose_le_pow_self n d)
      _ = ((n : ℝ) ^ d * Real.exp (-3 * ((d : ℝ) + 1) * Real.log (n : ℝ))) * r3 ^ s := by ring
      _ ≤ ((1 / (n : ℝ) ^ 2) * (1 / 2 : ℝ) ^ d) * r3 ^ s := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hpow_exp : (n : ℝ) ^ d = Real.exp ((d : ℝ) * Real.log (n : ℝ)) := by
            rw [Real.exp_nat_mul, Real.exp_log hn_pos]
          rw [hpow_exp, ← Real.exp_add]
          have hexp_le : (d : ℝ) * Real.log (n : ℝ) + -3 * ((d : ℝ) + 1) * Real.log (n : ℝ) ≤
              ((d + 1 : ℕ) : ℝ) * (-2 * Real.log (n : ℝ)) := by
            push_cast; nlinarith [hlog_pos]
          refine (Real.exp_le_exp.mpr hexp_le).trans ?_
          rw [Real.exp_nat_mul]
          have hbase : Real.exp (-2 * Real.log (n : ℝ)) = 1 / (n : ℝ) ^ 2 := by
            rw [show (-2 : ℝ) * Real.log (n : ℝ) = -(((2 : ℕ) : ℝ) * Real.log (n : ℝ)) by norm_num,
              Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos, one_div]
          rw [hbase, pow_succ']
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply pow_le_pow_left₀ (by positivity)
          have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  calc ∑ d ∈ Finset.range (n + 1), ∑ u ∈ U3.filter (fun u => n - wt u = d), term u
      ≤ ∑ d ∈ Finset.range (n + 1), ((1 / (n : ℝ) ^ 2) * (1 / 2 : ℝ) ^ d) * r3 ^ s :=
        Finset.sum_le_sum hlayer_le
    _ = (1 / (n : ℝ) ^ 2) * (∑ d ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ d) * r3 ^ s := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ (1 / (n : ℝ) ^ 2) * 2 * r3 ^ s := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact geom_sum_half_le_two (n + 1)
    _ = (2 / (n : ℝ) ^ 2) * r3 ^ s := by ring

private lemma sum_U2_le {n k T s : ℕ}
    (hk1 : 1 ≤ k) (hkk : 4 * k * k ≤ n) (h15n : 15 * (n : ℝ) ≤ (T : ℝ)) :
    ∑ u ∈ setU2 n k,
        ((orthBall n k u).card / ((ball n k).card : ℝ)) ^ (T + s) ≤
      1 * (14 / 15 : ℝ) ^ s := by
  let U2 := setU2 n k
  let r2 : ℝ := 14 / 15
  have hu2_le : ∀ u ∈ U2,
      ((orthBall n k u).card / ((ball n k).card : ℝ)) ^ (T + s) ≤ r2 ^ (T + s) := by
    intro u hu
    obtain ⟨_, hw1, hw2⟩ := Finset.mem_filter.mp hu
    exact pow_le_pow_left₀ (by positivity) (orth_ratio_regime2 hk1 hkk hw1 hw2) (T + s)
  calc ∑ u ∈ U2, ((orthBall n k u).card / ((ball n k).card : ℝ)) ^ (T + s)
      ≤ ∑ _u ∈ U2, r2 ^ (T + s) := Finset.sum_le_sum hu2_le
    _ = (U2.card : ℝ) * r2 ^ (T + s) := by simp
    _ ≤ (2 : ℝ) ^ n * (r2 ^ T * r2 ^ s) := by
        rw [pow_add]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hcard : U2.card ≤ 2 ^ n := by
          calc U2.card ≤ (Finset.univ : Finset (Vec n)).card := Finset.card_le_univ _
            _ = 2 ^ n := by simp [Fintype.card_pi, ZMod.card]
        exact_mod_cast hcard
    _ = ((2 : ℝ) ^ n * r2 ^ T) * r2 ^ s := by ring
    _ ≤ 1 * r2 ^ s := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hr2_exp : r2 ≤ Real.exp (-(1 / 15 : ℝ)) := by
          have h := Real.add_one_le_exp (-(1 / 15 : ℝ))
          dsimp [r2]; linarith
        have hr2T : r2 ^ T ≤ Real.exp (-(n : ℝ)) := by
          calc r2 ^ T ≤ (Real.exp (-(1 / 15 : ℝ))) ^ T := pow_le_pow_left₀ (by norm_num [r2]) hr2_exp T
            _ = Real.exp ((T : ℝ) * (-(1 / 15 : ℝ))) := (Real.exp_nat_mul _ T).symm
            _ ≤ Real.exp (-(n : ℝ)) := by apply Real.exp_le_exp.mpr; linarith
        have h2e : (2 : ℝ) * Real.exp (-1) ≤ 1 := by
          have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos 1)]
          exact he
        calc (2 : ℝ) ^ n * r2 ^ T
            ≤ (2 : ℝ) ^ n * Real.exp (-(n : ℝ)) := mul_le_mul_of_nonneg_left hr2T (by positivity)
          _ = ((2 : ℝ) * Real.exp (-1)) ^ n := by
              rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
          _ ≤ 1 ^ n := pow_le_pow_left₀ (by positivity) h2e n
          _ = 1 := one_pow n

private lemma failureReal_tail_le {n k T s : ℕ} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hn2 : 2 ≤ n) (hk1 : 1 ≤ k) (hkk : 4 * k * k ≤ n)
    (hk_log : c₁ * Real.log (n : ℝ) ≤ (k : ℝ))
    (hT_bound : (18 / c₁) * (n : ℝ) ≤ (T : ℝ))
    (h15n : 15 * (n : ℝ) ≤ (T : ℝ)) :
    failureReal n k (T + s) ≤
      (2 / (n : ℝ) ^ 2) * (Real.exp (-(1 / (3 * (n : ℝ))))) ^ s +
      (2 / (n : ℝ) ^ 2) * (Real.exp (-(1 / (6 * (n : ℝ))))) ^ s +
      1 * (14 / 15 : ℝ) ^ s := by
  have hkn : 4 * k ≤ n := by
    have : 4 * k * 1 ≤ 4 * k * k := Nat.mul_le_mul_left (4 * k) hk1
    omega
  refine le_trans (failureReal_le_sum_orth n k (T + s)) ?_
  let U := Finset.univ.erase (0 : Vec n)
  have hcov : U ⊆ (setU1 n k ∪ setU3 n k) ∪ setU2 n k := by
    intro u hu
    simp only [Finset.mem_union, setU1, setU3, setU2, Finset.mem_filter]
    by_cases h1 : 4 * k * wt u ≤ n
    · exact Or.inl (Or.inl ⟨hu, h1⟩)
    · by_cases h3 : 4 * k * (n - wt u) ≤ n
      · exact Or.inl (Or.inr ⟨hu, h3⟩)
      · exact Or.inr ⟨hu, Nat.lt_of_not_ge h1, Nat.lt_of_not_ge h3⟩
  let term : Vec n → ℝ := fun u => ((orthBall n k u).card / ((ball n k).card : ℝ)) ^ (T + s)
  have hterm_nn : ∀ u, 0 ≤ term u := fun u => by dsimp [term]; positivity
  have hsum_union : ∀ A B : Finset (Vec n),
      ∑ u ∈ A ∪ B, term u ≤ (∑ u ∈ A, term u) + ∑ u ∈ B, term u := by
    intro A B
    have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := term)
    have hnn : 0 ≤ ∑ u ∈ A ∩ B, term u := Finset.sum_nonneg (fun u _ => hterm_nn u)
    linarith
  have hsum_cov : ∑ u ∈ U, term u ≤
      (∑ u ∈ setU1 n k, term u) + (∑ u ∈ setU3 n k, term u) + (∑ u ∈ setU2 n k, term u) := by
    calc ∑ u ∈ U, term u
        ≤ ∑ u ∈ (setU1 n k ∪ setU3 n k) ∪ setU2 n k, term u :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov (fun u _ _ => hterm_nn u)
      _ ≤ (∑ u ∈ setU1 n k ∪ setU3 n k, term u) + ∑ u ∈ setU2 n k, term u :=
          hsum_union (setU1 n k ∪ setU3 n k) (setU2 n k)
      _ ≤ (∑ u ∈ setU1 n k, term u) + (∑ u ∈ setU3 n k, term u) + ∑ u ∈ setU2 n k, term u := by
          linarith [hsum_union (setU1 n k) (setU3 n k)]
  have h1 := sum_U1_le (s := s) hc₁ hn2 hk1 hkn hk_log hT_bound
  have h3 := sum_U3_le (s := s) hc₁ hn2 hk1 hkn hk_log hT_bound
  have h2 := sum_U2_le (s := s) hk1 hkk h15n
  exact hsum_cov.trans (add_le_add (add_le_add h1 h3) h2)

private lemma tsum_failure_tail_le {n k T : ℕ} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hn2 : 2 ≤ n) (hk1 : 1 ≤ k) (hkk : 4 * k * k ≤ n)
    (hk_log : c₁ * Real.log (n : ℝ) ≤ (k : ℝ))
    (hT_bound : (18 / c₁) * (n : ℝ) ≤ (T : ℝ))
    (h15n : 15 * (n : ℝ) ≤ (T : ℝ)) :
    ∑' s : ℕ, failure n k (T + s) ≤ ENNReal.ofReal 51 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  simp_rw [failure_eq_ofReal]
  let r1 : ℝ := Real.exp (-(1 / (3 * (n : ℝ))))
  let r3 : ℝ := Real.exp (-(1 / (6 * (n : ℝ))))
  let r2 : ℝ := 14 / 15
  have hr1_lt : r1 < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hr3_lt : r3 < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hts := tsum_ofReal_le_of_le_geom3
    (fun s => failureReal_nonneg n k (T + s))
    (by positivity) (by positivity) (by positivity)
    (Real.exp_pos _).le hr1_lt
    (Real.exp_pos _).le hr3_lt
    (by norm_num [r2]) (by norm_num [r2])
    (fun s => failureReal_tail_le (s := s) hc₁ hn2 hk1 hkk hk_log hT_bound h15n)
  refine hts.trans (ENNReal.ofReal_le_ofReal ?_)
  have hinv1 : (1 - r1)⁻¹ ≤ 6 * (n : ℝ) := by
    have h := inv_one_sub_exp_neg_le (x := 1 / (3 * (n : ℝ))) (by positivity) (by
      rw [div_le_one (by positivity)]; linarith)
    have heq : 2 / (1 / (3 * (n : ℝ))) = 6 * (n : ℝ) := by field_simp [hn_pos.ne']; ring
    linarith
  have hinv3 : (1 - r3)⁻¹ ≤ 12 * (n : ℝ) := by
    have h := inv_one_sub_exp_neg_le (x := 1 / (6 * (n : ℝ))) (by positivity) (by
      rw [div_le_one (by positivity)]; linarith)
    have heq : 2 / (1 / (6 * (n : ℝ))) = 12 * (n : ℝ) := by field_simp [hn_pos.ne']; ring
    linarith
  have hinv2 : (1 - r2)⁻¹ = 15 := by norm_num [r2]
  have h1 : (2 / (n : ℝ) ^ 2) * (1 - r1)⁻¹ ≤ 12 := by
    calc (2 / (n : ℝ) ^ 2) * (1 - r1)⁻¹
        ≤ (2 / (n : ℝ) ^ 2) * (6 * (n : ℝ)) := mul_le_mul_of_nonneg_left hinv1 (by positivity)
      _ = 12 / (n : ℝ) := by field_simp [hn_pos.ne']; ring
      _ ≤ 12 := by rw [div_le_iff₀ hn_pos]; linarith
  have h3 : (2 / (n : ℝ) ^ 2) * (1 - r3)⁻¹ ≤ 24 := by
    calc (2 / (n : ℝ) ^ 2) * (1 - r3)⁻¹
        ≤ (2 / (n : ℝ) ^ 2) * (12 * (n : ℝ)) := mul_le_mul_of_nonneg_left hinv3 (by positivity)
      _ = 24 / (n : ℝ) := by field_simp [hn_pos.ne']; ring
      _ ≤ 24 := by rw [div_le_iff₀ hn_pos]; linarith
  linarith

private lemma ennreal_tsum_split (f : ℕ → ℝ≥0∞) (T : ℕ) :
    ∑' t : ℕ, f t = (∑ t ∈ Finset.range T, f t) + ∑' s : ℕ, f (T + s) := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  apply le_antisymm
  · refine iSup_le fun N => ?_
    refine le_trans (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_left N T))) ?_
    rw [Finset.sum_range_add]
    exact le_iSup (fun M => (∑ t ∈ Finset.range T, f t) + ∑ s ∈ Finset.range M, f (T + s)) N
  · refine iSup_le fun M => ?_
    rw [← Finset.sum_range_add]
    exact le_iSup (fun N => ∑ t ∈ Finset.range N, f t) (T + M)

private lemma mean_le_linear {n k : ℕ} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hn2 : 2 ≤ n) (hk1 : 1 ≤ k) (hkk : 4 * k * k ≤ n)
    (hk_log : c₁ * Real.log (n : ℝ) ≤ (k : ℝ)) :
    mean n k ≤ ENNReal.ofReal ((max (18 / c₁) 15 + 52) * (n : ℝ)) := by
  let C : ℝ := max (18 / c₁) 15
  have hC1 : 18 / c₁ ≤ C := le_max_left _ _
  have hC2 : 15 ≤ C := le_max_right _ _
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 15) hC2
  let T : ℕ := Nat.ceil (C * (n : ℝ))
  have hCn_le_T : C * (n : ℝ) ≤ (T : ℝ) := Nat.le_ceil _
  have hT_lt : (T : ℝ) < C * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hT_bound : (18 / c₁) * (n : ℝ) ≤ (T : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right hC1 hn_pos.le) hCn_le_T
  have h15n : 15 * (n : ℝ) ≤ (T : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right hC2 hn_pos.le) hCn_le_T
  have hsplit : mean n k = (∑ t ∈ Finset.range T, S_mo_243757.failure n k t) +
      ∑' s : ℕ, S_mo_243757.failure n k (T + s) :=
    ennreal_tsum_split (S_mo_243757.failure n k) T
  rw [hsplit]
  have hhead : ∑ t ∈ Finset.range T, failure n k t ≤ ENNReal.ofReal (T : ℝ) := by
    calc ∑ t ∈ Finset.range T, failure n k t
        ≤ ∑ _t ∈ Finset.range T, (1 : ℝ≥0∞) := Finset.sum_le_sum (fun t _ => failure_le_one n k t)
      _ = (T : ℝ≥0∞) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      _ = ENNReal.ofReal (T : ℝ) := (ENNReal.ofReal_natCast T).symm
  have htail := tsum_failure_tail_le hc₁ hn2 hk1 hkk hk_log hT_bound h15n
  calc (∑ t ∈ Finset.range T, failure n k t) + ∑' s : ℕ, failure n k (T + s)
      ≤ ENNReal.ofReal (T : ℝ) + ENNReal.ofReal 51 := add_le_add hhead htail
    _ = ENNReal.ofReal ((T : ℝ) + 51) := (ENNReal.ofReal_add (Nat.cast_nonneg T) (by norm_num)).symm
    _ ≤ ENNReal.ofReal ((C + 52) * (n : ℝ)) := by
        apply ENNReal.ofReal_le_ofReal
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have h52 : (52 : ℝ) ≤ 52 * (n : ℝ) := by linarith
        linarith

theorem h1_proof : OMA.R_mo_243757_R1.H1 := by
  intro k hk
  obtain ⟨hupper, hlower⟩ := hk
  rw [Asymptotics.isBigO_iff] at hupper hlower
  obtain ⟨c₂, hc₂⟩ := hupper
  obtain ⟨c₁inv, hc₁inv⟩ := hlower
  have hc₁inv_pos : 0 < max c₁inv 1 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  let c₁ : ℝ := (max c₁inv 1)⁻¹
  have hc₁_pos : 0 < c₁ := inv_pos.mpr hc₁inv_pos
  have hlog_o_sqrt : (fun n : ℕ => Real.log (n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ ((1 / 2 : ℝ))) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp_tendsto tendsto_natCast_atTop_atTop
  have hlog_sq_o : (fun n : ℕ => (Real.log (n : ℝ)) ^ 2) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
    have hmul := hlog_o_sqrt.mul hlog_o_sqrt
    refine hmul.congr' (Eventually.of_forall fun n => by ring) ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < n))]
    norm_num
  have hlog_sq_small : ∀ᶠ n : ℕ in atTop,
      4 * (max c₂ 1) ^ 2 * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) := by
    have hpos : (0 : ℝ) < (4 * (max c₂ 1) ^ 2)⁻¹ := by
      have : (0 : ℝ) < max c₂ 1 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
      positivity
    filter_upwards [hlog_sq_o.bound hpos, eventually_ge_atTop (1 : ℕ)] with n hn hge
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg n)] at hn
    have h4pos : (0 : ℝ) < 4 * (max c₂ 1) ^ 2 := by
      have : (0 : ℝ) < max c₂ 1 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
      positivity
    have := mul_le_mul_of_nonneg_left hn h4pos.le
    rw [← mul_assoc, mul_inv_cancel₀ h4pos.ne', one_mul] at this
    exact this
  have hlog_big : ∀ᶠ n : ℕ in atTop, 1 ≤ c₁ * Real.log (n : ℝ) := by
    have htend : Tendsto (fun n : ℕ => c₁ * Real.log (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hc₁_pos
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    exact htend.eventually_ge_atTop 1
  let M : ℝ := max (18 / c₁) 15 + 52
  have hM_pos : 0 < M := by
    have : (15 : ℝ) ≤ max (18 / c₁) 15 := le_max_right _ _
    linarith
  have hev_bounds : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) / 2 ≤ (mean n (k n)).toReal ∧ (mean n (k n)).toReal ≤ M * (n : ℝ) := by
    filter_upwards [hc₂, hc₁inv, hlog_sq_small, hlog_big, eventually_ge_atTop (2 : ℕ)] with
        n hup hlo hsq hbig hn2
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    rw [Real.norm_of_nonneg (Nat.cast_nonneg (k n)), Real.norm_of_nonneg hlog_nn] at hup
    rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg (Nat.cast_nonneg (k n))] at hlo
    have hk_ge_log : c₁ * Real.log (n : ℝ) ≤ (k n : ℝ) := by
      have h1 : Real.log (n : ℝ) ≤ max c₁inv 1 * (k n : ℝ) :=
        hlo.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
      have h2 := mul_le_mul_of_nonneg_left h1 hc₁_pos.le
      rw [← mul_assoc, inv_mul_cancel₀ hc₁inv_pos.ne', one_mul] at h2
      exact h2
    have hk_le_log : (k n : ℝ) ≤ max c₂ 1 * Real.log (n : ℝ) :=
      hup.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_nn)
    have hk1 : 1 ≤ k n := by
      have : (1 : ℝ) ≤ (k n : ℝ) := hbig.trans hk_ge_log
      exact_mod_cast this
    have hkk : 4 * k n * k n ≤ n := by
      have hR : (4 : ℝ) * (k n : ℝ) * (k n : ℝ) ≤ (n : ℝ) := by
        have h1 : (k n : ℝ) ^ 2 ≤ (max c₂ 1 * Real.log (n : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le_log 2
        nlinarith
      exact_mod_cast hR
    have hmean_le : mean n (k n) ≤ ENNReal.ofReal (M * (n : ℝ)) :=
      mean_le_linear hc₁_pos hn2 hk1 hkk hk_ge_log
    have hmean_ge : ENNReal.ofReal ((n : ℝ) / 2) ≤ mean n (k n) :=
      mean_ge_half_n (by omega)
    have hne_top : mean n (k n) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmean_le
    constructor
    · have h1 := ENNReal.toReal_mono hne_top hmean_ge
      rwa [ENNReal.toReal_ofReal (by positivity)] at h1
    · have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmean_le
      rwa [ENNReal.toReal_ofReal (by positivity)] at h2
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨M, ?_⟩
    filter_upwards [hev_bounds] with n ⟨_, hup⟩
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg (Nat.cast_nonneg n)]
    exact hup
  · rw [Asymptotics.isBigO_iff]
    refine ⟨2, ?_⟩
    filter_upwards [hev_bounds] with n ⟨hlo, _⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg n), Real.norm_of_nonneg ENNReal.toReal_nonneg]
    linarith

end OMA.P_mo_243757_R1_H1

theorem OMA.solution : OMA.R_mo_243757_R1.H1 :=
  OMA.P_mo_243757_R1_H1.h1_proof
