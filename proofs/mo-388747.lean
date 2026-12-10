import OMAStatements.S_mo_388747

open OMA.S_mo_388747

namespace OMA.P_mo_388747

private lemma bettiNum_zero_add_rank
    (K : Type) [Field K] (V : ℕ → Type)
    [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)] [∀ k, FiniteDimensional K (V k)]
    (d : (k : ℕ) → V (k + 1) →ₗ[K] V k) :
    bettiNum K V d 0 + Module.finrank K (LinearMap.range (d 0)) = Module.finrank K (V 0) := by
  unfold bettiNum
  exact Submodule.finrank_quotient_add_finrank (LinearMap.range (d 0))

private lemma bettiNum_succ_add_ranks
    (K : Type) [Field K] (V : ℕ → Type)
    [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)] [∀ k, FiniteDimensional K (V k)]
    (d : (k : ℕ) → V (k + 1) →ₗ[K] V k)
    (hd : ∀ k, (d k).comp (d (k + 1)) = 0) (k : ℕ) :
    bettiNum K V d (k + 1) +
      Module.finrank K (LinearMap.range (d k)) +
      Module.finrank K (LinearMap.range (d (k + 1))) =
    Module.finrank K (V (k + 1)) := by
  simp only [bettiNum]
  have hle : LinearMap.range (d (k + 1)) ≤ LinearMap.ker (d k) := by
    rintro y ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    have hcomp := LinearMap.congr_fun (hd k) x
    simpa [LinearMap.comp_apply] using hcomp
  have hcomap :
      Module.finrank K
        ((LinearMap.range (d (k + 1))).comap (LinearMap.ker (d k)).subtype) =
      Module.finrank K (LinearMap.range (d (k + 1))) :=
    (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have hquot := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range (d (k + 1))).comap (LinearMap.ker (d k)).subtype)
  rw [hcomap] at hquot
  have hrk := LinearMap.finrank_range_add_finrank_ker (d k)
  omega

private lemma part1_morse_field
    (K : Type) [Field K] (V : ℕ → Type)
    [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)] [∀ k, FiniteDimensional K (V k)]
    (d : (k : ℕ) → V (k + 1) →ₗ[K] V k)
    (hd : ∀ k, (d k).comp (d (k + 1)) = 0) :
    (∀ k, bettiNum K V d k ≤ Module.finrank K (V k)) ∧
    (∀ m,
      (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - k) * (Module.finrank K (V k) : ℤ)) -
      (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - k) * (bettiNum K V d k : ℤ)) =
        (Module.finrank K (LinearMap.range (d m)) : ℤ)) ∧
    (∀ N, d N = 0 →
      ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (Module.finrank K (V k) : ℤ) =
      ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (bettiNum K V d k : ℤ)) := by
  have hweak : ∀ k, bettiNum K V d k ≤ Module.finrank K (V k) := by
    intro k
    cases k with
    | zero =>
      have h0 := bettiNum_zero_add_rank K V d
      omega
    | succ k =>
      have hs := bettiNum_succ_add_ranks K V d hd k
      omega
  have hstrong : ∀ m,
      (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - k) * (Module.finrank K (V k) : ℤ)) -
      (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - k) * (bettiNum K V d k : ℤ)) =
        (Module.finrank K (LinearMap.range (d m)) : ℤ) := by
    intro m
    induction m with
    | zero =>
      have h0 := bettiNum_zero_add_rank K V d
      simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_zero, pow_zero, one_mul]
      omega
    | succ m ih =>
      rw [Finset.sum_range_succ (fun k => (-1 : ℤ) ^ (m + 1 - k) * (Module.finrank K (V k) : ℤ)),
        Finset.sum_range_succ (fun k => (-1 : ℤ) ^ (m + 1 - k) * (bettiNum K V d k : ℤ))]
      have hshift1 :
          ∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m + 1 - k) * (Module.finrank K (V k) : ℤ) =
          -(∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - k) * (Module.finrank K (V k) : ℤ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl ?_
        intro k hk
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hsub : m + 1 - k = (m - k) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      have hshift2 :
          ∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m + 1 - k) * (bettiNum K V d k : ℤ) =
          -(∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - k) * (bettiNum K V d k : ℤ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl ?_
        intro k hk
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hsub : m + 1 - k = (m - k) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      rw [hshift1, hshift2]
      simp only [Nat.sub_self, pow_zero, one_mul]
      have hs := bettiNum_succ_add_ranks K V d hd m
      linarith [ih, show (bettiNum K V d (m + 1) : ℤ) +
        (Module.finrank K (LinearMap.range (d m)) : ℤ) +
        (Module.finrank K (LinearMap.range (d (m + 1))) : ℤ) =
        (Module.finrank K (V (m + 1)) : ℤ) by exact_mod_cast hs]
  refine ⟨hweak, hstrong, ?_⟩
  intro N hN
  have hrm : Module.finrank K (LinearMap.range (d N)) = 0 := by
    rw [hN, LinearMap.range_zero, finrank_bot]
  have hst := hstrong N
  rw [hrm, Nat.cast_zero] at hst
  have heq :
      ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ (N - k) * (Module.finrank K (V k) : ℤ) =
      ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ (N - k) * (bettiNum K V d k : ℤ) := by
    linarith
  have hmul := congr_arg (fun z : ℤ => (-1 : ℤ) ^ N * z) heq
  simp only [Finset.mul_sum] at hmul
  have hsign : ∀ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ N * (-1 : ℤ) ^ (N - k) = (-1 : ℤ) ^ k := by
    intro k hk
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 : (-1 : ℤ) ^ (N - k) * (-1 : ℤ) ^ k = (-1 : ℤ) ^ N := by
      rw [← pow_add, Nat.sub_add_cancel hkN]
    have h2 : (-1 : ℤ) ^ (N - k) * (-1 : ℤ) ^ (N - k) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    calc
      (-1 : ℤ) ^ N * (-1 : ℤ) ^ (N - k)
          = ((-1 : ℤ) ^ (N - k) * (-1 : ℤ) ^ k) * (-1 : ℤ) ^ (N - k) := by rw [h1]
      _ = ((-1 : ℤ) ^ (N - k) * (-1 : ℤ) ^ (N - k)) * (-1 : ℤ) ^ k := by ring
      _ = (-1 : ℤ) ^ k := by rw [h2, one_mul]
  have hlhs :
      ∑ k ∈ Finset.range (N + 1),
        (-1 : ℤ) ^ N * ((-1 : ℤ) ^ (N - k) * (Module.finrank K (V k) : ℤ)) =
      ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (Module.finrank K (V k) : ℤ) := by
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [← mul_assoc, hsign k hk]
  have hrhs :
      ∑ k ∈ Finset.range (N + 1),
        (-1 : ℤ) ^ N * ((-1 : ℤ) ^ (N - k) * (bettiNum K V d k : ℤ)) =
      ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (bettiNum K V d k : ℤ) := by
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [← mul_assoc, hsign k hk]
  rw [hlhs, hrhs] at hmul
  exact hmul

private lemma toLin'_single (F : Type) [Field F] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) F) (j : Fin n) :
    Matrix.toLin' M (Pi.single j 1) = fun i => M i j := by
  funext i
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma range_toLin'_eq_span_cols (F : Type) [Field F] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) F) :
    LinearMap.range (Matrix.toLin' M) =
      Submodule.span F (Set.range (fun j : Fin n => fun i : Fin m => M i j)) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    have hdecomp : Matrix.toLin' M x = ∑ j : Fin n, x j • (fun i : Fin m => M i j) := by
      funext i
      simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, mul_comm]
    rw [hdecomp]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨Pi.single j 1, toLin'_single F M j⟩

private lemma linearIndependent_rat_of_zmod
    (p : ℕ) [hp : Fact p.Prime] {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → Fin m → ℤ)
    (hind : LinearIndependent (ZMod p) (fun t : ι => fun i : Fin m => (v t i : ZMod p))) :
    LinearIndependent ℚ (fun t : ι => fun i : Fin m => (v t i : ℚ)) := by
  rw [Fintype.linearIndependent_iff]
  intro q hq
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨t₀, ht₀⟩
  let D : ℕ := ∏ t : ι, (q t).den
  have hD_pos : 0 < D := Finset.prod_pos fun t _ => (q t).pos
  let a : ι → ℤ := fun t => (q t).num * ((D / (q t).den : ℕ) : ℤ)
  have ha_rat : ∀ t : ι, (a t : ℚ) = (D : ℚ) * q t := by
    intro t
    have hdvd : (q t).den ∣ D := Finset.dvd_prod_of_mem (fun u => (q u).den) (Finset.mem_univ t)
    have hmul_nat : (D / (q t).den) * (q t).den = D := Nat.div_mul_cancel hdvd
    have hmul_q : ((D / (q t).den : ℕ) : ℚ) * ((q t).den : ℚ) = (D : ℚ) := by
      exact_mod_cast hmul_nat
    have hden_ne : ((q t).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q t).den_nz
    have hq_eq : q t = ((q t).num : ℚ) / ((q t).den : ℚ) := (Rat.num_div_den (q t)).symm
    calc
      (a t : ℚ) = ((q t).num : ℚ) * ((D / (q t).den : ℕ) : ℚ) := by
        dsimp only [a]
        rw [Int.cast_mul, Int.cast_natCast]
      _ = (((q t).num : ℚ) / ((q t).den : ℚ)) *
            (((D / (q t).den : ℕ) : ℚ) * ((q t).den : ℚ)) := by
            field_simp [hden_ne]
      _ = (D : ℚ) * q t := by rw [← hq_eq, hmul_q, mul_comm]
  have ha_sum : ∀ i : Fin m, ∑ t : ι, a t * v t i = 0 := by
    intro i
    apply Int.cast_injective (α := ℚ)
    push_cast
    have hi := congr_fun hq i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    calc
      ∑ t : ι, (a t : ℚ) * (v t i : ℚ)
          = ∑ t : ι, ((D : ℚ) * q t) * (v t i : ℚ) := by
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [ha_rat t]
      _ = (D : ℚ) * ∑ t : ι, q t * (v t i : ℚ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ => by ring
      _ = 0 := by rw [hi, mul_zero]
  have ha₀_ne : a t₀ ≠ 0 := by
    intro h0
    have hq0 := ha_rat t₀
    rw [h0, Int.cast_zero] at hq0
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD_pos)
    exact ht₀ ((mul_eq_zero.mp hq0.symm).resolve_left hD_ne)
  let g : ℕ := Finset.univ.gcd (fun t : ι => (a t).natAbs)
  have hg_pos : 0 < g := by
    apply Nat.pos_of_ne_zero
    intro hg0
    have hdvd0 : g ∣ (a t₀).natAbs := Finset.gcd_dvd (Finset.mem_univ t₀)
    rw [hg0, zero_dvd_iff] at hdvd0
    exact ha₀_ne (Int.natAbs_eq_zero.mp hdvd0)
  let b : ι → ℤ := fun t => a t / (g : ℤ)
  have hgb : ∀ t : ι, (g : ℤ) * b t = a t := by
    intro t
    have hdvd : (g : ℤ) ∣ a t := by
      have hd : g ∣ (a t).natAbs := Finset.gcd_dvd (Finset.mem_univ t)
      exact Int.natCast_dvd.mpr hd
    exact Int.mul_ediv_cancel' hdvd
  have hb_sum : ∀ i : Fin m, ∑ t : ι, b t * v t i = 0 := by
    intro i
    have hg_ne : (g : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hg_pos)
    apply mul_left_cancel₀ hg_ne
    rw [mul_zero, Finset.mul_sum]
    have hrew : ∑ t : ι, (g : ℤ) * (b t * v t i) = ∑ t : ι, a t * v t i := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← mul_assoc, hgb t]
    rw [hrew]
    exact ha_sum i
  have hb_not_all_dvd : ∃ t₁ : ι, ¬ ((p : ℤ) ∣ b t₁) := by
    by_contra hall
    push Not at hall
    have hdvd_pg : p * g ∣ g := by
      apply Finset.dvd_gcd
      intro t _
      have hdvd_b : p ∣ (b t).natAbs := Int.natCast_dvd.mp (hall t)
      have ha_abs : (a t).natAbs = g * (b t).natAbs := by
        rw [← hgb t, Int.natAbs_mul, Int.natAbs_natCast]
      rw [ha_abs, mul_comm p g]
      exact Nat.mul_dvd_mul_left g hdvd_b
    have hle : p * g ≤ g := Nat.le_of_dvd hg_pos hdvd_pg
    have hp2 : 2 ≤ p := hp.out.two_le
    nlinarith
  rcases hb_not_all_dvd with ⟨t₁, ht₁⟩
  have hmod : ∑ t : ι, (b t : ZMod p) • (fun i : Fin m => (v t i : ZMod p)) = 0 := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hcast := congr_arg (Int.cast : ℤ → ZMod p) (hb_sum i)
    simpa using hcast
  have hb₁_zero : (b t₁ : ZMod p) = 0 :=
    (Fintype.linearIndependent_iff.mp hind) (fun t => (b t : ZMod p)) hmod t₁
  exact ht₁ ((ZMod.intCast_zmod_eq_zero_iff_dvd (b t₁) p).mp hb₁_zero)

private lemma matRankOver_zmod_le_rat
    (p : ℕ) [Fact p.Prime] {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    matRankOver (ZMod p) A ≤ matRankOver ℚ A := by
  unfold matRankOver
  let cols_p : Fin n → Fin m → ZMod p := fun j i => (A i j : ZMod p)
  have hspan_p :
      LinearMap.range (Matrix.toLin' (A.map (Int.cast : ℤ → ZMod p))) =
        Submodule.span (ZMod p) (Set.range cols_p) := by
    simpa [cols_p] using range_toLin'_eq_span_cols (ZMod p) (A.map (Int.cast : ℤ → ZMod p))
  rcases exists_linearIndependent (ZMod p) (Set.range cols_p) with ⟨s, hs_sub, hs_span, hs_ind⟩
  let _ : Fintype s := Set.Finite.fintype (Set.toFinite s)
  classical
  have hcard_eq :
      Fintype.card s =
        Module.finrank (ZMod p) (LinearMap.range (Matrix.toLin' (A.map (Int.cast : ℤ → ZMod p)))) := by
    rw [hspan_p, ← hs_span]
    have hcard := finrank_span_eq_card hs_ind
    rw [Subtype.range_coe] at hcard
    exact hcard.symm
  have hj_ex : ∀ x : s, ∃ j : Fin n, cols_p j = x.1 := fun x => hs_sub x.2
  choose j_of hj_of using hj_ex
  have hind_p :
      LinearIndependent (ZMod p) (fun x : s => fun i : Fin m => (A i (j_of x) : ZMod p)) := by
    have heq : (fun x : s => fun i : Fin m => (A i (j_of x) : ZMod p)) = (fun x : s => x.1) := by
      funext x
      exact hj_of x
    rw [heq]
    exact hs_ind
  have hind_q :
      LinearIndependent ℚ (fun x : s => fun i : Fin m => (A i (j_of x) : ℚ)) :=
    linearIndependent_rat_of_zmod p (fun x i => A i (j_of x)) hind_p
  let Wq := LinearMap.range (Matrix.toLin' (A.map (Int.cast : ℤ → ℚ)))
  have hmem_q : ∀ x : s, (fun i : Fin m => (A i (j_of x) : ℚ)) ∈ Wq := by
    intro x
    refine ⟨Pi.single (j_of x) 1, ?_⟩
    simpa [Matrix.map_apply] using toLin'_single ℚ (A.map (Int.cast : ℤ → ℚ)) (j_of x)
  let f : s → Wq := fun x => ⟨fun i => (A i (j_of x) : ℚ), hmem_q x⟩
  have hind_f : LinearIndependent ℚ f :=
    LinearIndependent.of_comp Wq.subtype hind_q
  rw [← hcard_eq]
  exact hind_f.fintype_card_le_finrank

private lemma map_mul_zero_toLin' (F : Type) [Field F] (c : ℕ → ℕ)
    (d : (k : ℕ) → Matrix (Fin (c k)) (Fin (c (k + 1))) ℤ)
    (hd : ∀ k, d k * d (k + 1) = 0) (k : ℕ) :
    (Matrix.toLin' ((d k).map (Int.cast : ℤ → F))).comp
      (Matrix.toLin' ((d (k + 1)).map (Int.cast : ℤ → F))) = 0 := by
  rw [← Matrix.toLin'_mul]
  have hmap :
      ((d k).map (Int.cast : ℤ → F)) * ((d (k + 1)).map (Int.cast : ℤ → F)) =
      ((d k * d (k + 1)).map (Int.cast : ℤ → F)) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.map_apply]
  rw [hmap, hd k]
  have hz : (0 : Matrix (Fin (c k)) (Fin (c (k + 2))) ℤ).map (Int.cast : ℤ → F) = 0 := by
    ext i j
    simp
  rw [hz, map_zero]

private lemma bettiOver_zero_add_rank (F : Type) [Field F] (c : ℕ → ℕ)
    (d : (k : ℕ) → Matrix (Fin (c k)) (Fin (c (k + 1))) ℤ) :
    bettiOver F c d 0 + matRankOver F (d 0) = c 0 := by
  have h := bettiNum_zero_add_rank F (fun n => Fin (c n) → F)
    (fun n => Matrix.toLin' ((d n).map (Int.cast : ℤ → F)))
  simpa [bettiOver, matRankOver] using h

private lemma bettiOver_succ_add_ranks (F : Type) [Field F] (c : ℕ → ℕ)
    (d : (k : ℕ) → Matrix (Fin (c k)) (Fin (c (k + 1))) ℤ)
    (hd : ∀ k, d k * d (k + 1) = 0) (k : ℕ) :
    bettiOver F c d (k + 1) + matRankOver F (d k) + matRankOver F (d (k + 1)) = c (k + 1) := by
  have h := bettiNum_succ_add_ranks F (fun n => Fin (c n) → F)
    (fun n => Matrix.toLin' ((d n).map (Int.cast : ℤ → F)))
    (map_mul_zero_toLin' F c d hd) k
  simpa [bettiOver, matRankOver] using h

private lemma part2_dominance
    (p : ℕ) [Fact p.Prime] (c : ℕ → ℕ)
    (d : (k : ℕ) → Matrix (Fin (c k)) (Fin (c (k + 1))) ℤ)
    (hd : ∀ k, d k * d (k + 1) = 0) :
    (∀ k, matRankOver (ZMod p) (d k) ≤ matRankOver ℚ (d k)) ∧
    (∀ k, bettiOver ℚ c d k ≤ bettiOver (ZMod p) c d k ∧
          bettiOver (ZMod p) c d k ≤ c k) ∧
    (∀ m,
      (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - k) * (bettiOver ℚ c d k : ℤ)) ≤
      (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - k) * (bettiOver (ZMod p) c d k : ℤ)) ∧
      (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - k) * (bettiOver (ZMod p) c d k : ℤ)) ≤
      (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - k) * (c k : ℤ))) := by
  have hrk : ∀ k, matRankOver (ZMod p) (d k) ≤ matRankOver ℚ (d k) :=
    fun k => matRankOver_zmod_le_rat p (d k)
  refine ⟨hrk, ?_, ?_⟩
  · intro k
    cases k with
    | zero =>
      have hq := bettiOver_zero_add_rank ℚ c d
      have hp := bettiOver_zero_add_rank (ZMod p) c d
      have hle := hrk 0
      omega
    | succ k =>
      have hq := bettiOver_succ_add_ranks ℚ c d hd k
      have hp := bettiOver_succ_add_ranks (ZMod p) c d hd k
      have hle1 := hrk k
      have hle2 := hrk (k + 1)
      omega
  · intro m
    have hstQ := (part1_morse_field ℚ (fun n => Fin (c n) → ℚ)
      (fun n => Matrix.toLin' ((d n).map (Int.cast : ℤ → ℚ)))
      (map_mul_zero_toLin' ℚ c d hd)).2.1 m
    have hstP := (part1_morse_field (ZMod p) (fun n => Fin (c n) → ZMod p)
      (fun n => Matrix.toLin' ((d n).map (Int.cast : ℤ → ZMod p)))
      (map_mul_zero_toLin' (ZMod p) c d hd)).2.1 m
    simp only [Module.finrank_pi, Fintype.card_fin] at hstQ hstP
    change (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - k) * (c k : ℤ)) -
      (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - k) * (bettiOver ℚ c d k : ℤ)) =
      (matRankOver ℚ (d m) : ℤ) at hstQ
    change (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - k) * (c k : ℤ)) -
      (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - k) * (bettiOver (ZMod p) c d k : ℤ)) =
      (matRankOver (ZMod p) (d m) : ℤ) at hstP
    have hle : (matRankOver (ZMod p) (d m) : ℤ) ≤ (matRankOver ℚ (d m) : ℤ) :=
      Int.ofNat_le.mpr (hrk m)
    have hnn : (0 : ℤ) ≤ (matRankOver (ZMod p) (d m) : ℤ) := Nat.cast_nonneg _
    constructor <;> linarith

private lemma matRankOver_zero (F : Type) [Field F] {m n : ℕ} :
    matRankOver F (0 : Matrix (Fin m) (Fin n) ℤ) = 0 := by
  unfold matRankOver
  have hz : (0 : Matrix (Fin m) (Fin n) ℤ).map (Int.cast : ℤ → F) = 0 := by
    ext i j; simp
  rw [hz, map_zero, LinearMap.range_zero, finrank_bot]

private lemma entry_eq_zero_of_map_zero {F : Type} [Field F] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} (h : A.map (Int.cast : ℤ → F) = 0)
    (i : Fin m) (j : Fin n) : (A i j : F) = 0 :=
  congr_fun (congr_fun h i) j

private lemma matRankOver_col_eq_one (F : Type) [Field F] {m : ℕ}
    (A : Matrix (Fin m) (Fin 1) ℤ) (h : A.map (Int.cast : ℤ → F) ≠ 0) :
    matRankOver F A = 1 := by
  unfold matRankOver
  have hle : Module.finrank F (LinearMap.range (Matrix.toLin' (A.map (Int.cast : ℤ → F)))) ≤ 1 := by
    have h1 := LinearMap.finrank_range_le (Matrix.toLin' (A.map (Int.cast : ℤ → F)))
    simpa using h1
  have hne : LinearMap.range (Matrix.toLin' (A.map (Int.cast : ℤ → F))) ≠ ⊥ := by
    intro hbot
    apply h
    ext i j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    have hmem : Matrix.toLin' (A.map (Int.cast : ℤ → F)) (Pi.single 0 1) ∈
        LinearMap.range (Matrix.toLin' (A.map (Int.cast : ℤ → F))) := ⟨Pi.single 0 1, rfl⟩
    rw [hbot, Submodule.mem_bot, toLin'_single] at hmem
    exact congr_fun hmem i
  have hne0 : Module.finrank F (LinearMap.range (Matrix.toLin' (A.map (Int.cast : ℤ → F)))) ≠ 0 := by
    intro h0
    exact hne (Submodule.finrank_eq_zero.mp h0)
  omega

private lemma matRankOver_row_eq_one (F : Type) [Field F] {n : ℕ}
    (A : Matrix (Fin 1) (Fin n) ℤ) (h : A.map (Int.cast : ℤ → F) ≠ 0) :
    matRankOver F A = 1 := by
  unfold matRankOver
  have hle : Module.finrank F (LinearMap.range (Matrix.toLin' (A.map (Int.cast : ℤ → F)))) ≤ 1 := by
    have h1 := Submodule.finrank_le (LinearMap.range (Matrix.toLin' (A.map (Int.cast : ℤ → F))))
    simpa using h1
  have hne : LinearMap.range (Matrix.toLin' (A.map (Int.cast : ℤ → F))) ≠ ⊥ := by
    intro hbot
    apply h
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have hmem : Matrix.toLin' (A.map (Int.cast : ℤ → F)) (Pi.single j 1) ∈
        LinearMap.range (Matrix.toLin' (A.map (Int.cast : ℤ → F))) := ⟨Pi.single j 1, rfl⟩
    rw [hbot, Submodule.mem_bot, toLin'_single] at hmem
    exact congr_fun hmem 0
  have hne0 : Module.finrank F (LinearMap.range (Matrix.toLin' (A.map (Int.cast : ℤ → F)))) ≠ 0 := by
    intro h0
    exact hne (Submodule.finrank_eq_zero.mp h0)
  omega

private lemma matRankOver_eq_zero_of_map_zero (F : Type) [Field F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (h : A.map (Int.cast : ℤ → F) = 0) :
    matRankOver F A = 0 := by
  unfold matRankOver
  rw [h, map_zero, LinearMap.range_zero, finrank_bot]

private lemma kleinDiff_sq (k : ℕ) : kleinDiff k * kleinDiff (k + 1) = 0 := by
  match k with
  | 0 => simp [kleinDiff]
  | 1 => simp [kleinDiff]
  | k + 2 => simp [kleinDiff]

private lemma lens5Diff_sq (k : ℕ) : lens5Diff k * lens5Diff (k + 1) = 0 := by
  match k with
  | 0 => simp [lens5Diff]
  | 1 => simp [lens5Diff]
  | k + 2 => simp [lens5Diff]

private lemma mixedDiff_sq (k : ℕ) : mixedDiff k * mixedDiff (k + 1) = 0 := by
  match k with
  | 0 => simp [mixedDiff]
  | 1 =>
    ext i j
    simp only [mixedDiff, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro t _
    split_ifs <;> omega
  | 2 => simp [mixedDiff]
  | k + 3 => simp [mixedDiff]

private lemma klein_betti_eval (F : Type) [Field F] :
    bettiOver F kleinRanks kleinDiff 1 + matRankOver F (kleinDiff 1) = 2 := by
  have h := bettiOver_succ_add_ranks F kleinRanks kleinDiff kleinDiff_sq 0
  have h0 : matRankOver F (kleinDiff 0) = 0 := matRankOver_zero F
  rw [h0] at h
  simpa [kleinRanks] using h

private lemma lens5_betti_eval (F : Type) [Field F] :
    bettiOver F lens5Ranks lens5Diff 1 + matRankOver F (lens5Diff 1) = 1 := by
  have h := bettiOver_succ_add_ranks F lens5Ranks lens5Diff lens5Diff_sq 0
  have h0 : matRankOver F (lens5Diff 0) = 0 := matRankOver_zero F
  rw [h0] at h
  simpa [lens5Ranks] using h

private lemma mixed_betti_eval (F : Type) [Field F] :
    bettiOver F mixedRanks mixedDiff 2 +
      matRankOver F (mixedDiff 1) + matRankOver F (mixedDiff 2) = 2 := by
  have h := bettiOver_succ_add_ranks F mixedRanks mixedDiff mixedDiff_sq 1
  simpa [mixedRanks] using h

private lemma part3_benchmarks :
    (∀ k, kleinDiff k * kleinDiff (k + 1) = 0) ∧
    bettiOver ℚ kleinRanks kleinDiff 1 = 1 ∧
    bettiOver (ZMod 2) kleinRanks kleinDiff 1 = 2 ∧
    (∀ [Fact (Nat.Prime 5)], bettiOver (ZMod 5) kleinRanks kleinDiff 1 = 1) ∧
    (∀ k, lens5Diff k * lens5Diff (k + 1) = 0) ∧
    bettiOver ℚ lens5Ranks lens5Diff 1 = 0 ∧
    bettiOver (ZMod 2) lens5Ranks lens5Diff 1 = 0 ∧
    (∀ [Fact (Nat.Prime 5)], bettiOver (ZMod 5) lens5Ranks lens5Diff 1 = 1) := by
  refine ⟨kleinDiff_sq, ?_, ?_, ?_, lens5Diff_sq, ?_, ?_, ?_⟩
  · have h := klein_betti_eval ℚ
    have hr : matRankOver ℚ (kleinDiff 1) = 1 := by
      apply matRankOver_col_eq_one ℚ (kleinDiff 1)
      intro h0
      have h00 := entry_eq_zero_of_map_zero h0 ⟨0, by decide⟩ ⟨0, by decide⟩
      simp [kleinDiff] at h00
    omega
  · have h := klein_betti_eval (ZMod 2)
    have hr : matRankOver (ZMod 2) (kleinDiff 1) = 0 := by
      apply matRankOver_eq_zero_of_map_zero (ZMod 2) (kleinDiff 1)
      ext i j
      fin_cases i <;> fin_cases j <;> decide
    omega
  · intro _
    have h := klein_betti_eval (ZMod 5)
    have hr : matRankOver (ZMod 5) (kleinDiff 1) = 1 := by
      apply matRankOver_col_eq_one (ZMod 5) (kleinDiff 1)
      intro h0
      have h00 := entry_eq_zero_of_map_zero h0 ⟨0, by decide⟩ ⟨0, by decide⟩
      have h2 : ((2 : ℕ) : ZMod 5) = 0 := by simpa [kleinDiff] using h00
      have hdvd : 5 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 5).mp h2
      omega
    omega
  · have h := lens5_betti_eval ℚ
    have hr : matRankOver ℚ (lens5Diff 1) = 1 := by
      apply matRankOver_col_eq_one ℚ (lens5Diff 1)
      intro h0
      have h00 := entry_eq_zero_of_map_zero h0 ⟨0, by decide⟩ ⟨0, by decide⟩
      simp [lens5Diff] at h00
    omega
  · have h := lens5_betti_eval (ZMod 2)
    have hr : matRankOver (ZMod 2) (lens5Diff 1) = 1 := by
      apply matRankOver_col_eq_one (ZMod 2) (lens5Diff 1)
      intro h0
      have h00 := entry_eq_zero_of_map_zero h0 ⟨0, by decide⟩ ⟨0, by decide⟩
      have h5 : ((5 : ℕ) : ZMod 2) = 0 := by simpa [lens5Diff] using h00
      have hdvd : 2 ∣ 5 := (ZMod.natCast_eq_zero_iff 5 2).mp h5
      omega
    omega
  · intro _
    have h := lens5_betti_eval (ZMod 5)
    have hr : matRankOver (ZMod 5) (lens5Diff 1) = 0 := by
      apply matRankOver_eq_zero_of_map_zero (ZMod 5) (lens5Diff 1)
      ext i j
      simp [lens5Diff, Matrix.map_apply]
      rfl
    omega

private lemma part4_pitcher :
    (∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (c : ℕ → ℕ)
      (d : (k : ℕ) → Matrix (Fin (c k)) (Fin (c (k + 1))) ℤ),
      (∀ k, d k * d (k + 1) = 0) →
      ∀ k, bettiOver ℚ c d (k + 1) + torsRank p c d k + torsRank q c d (k + 1) ≤
        c (k + 1)) ∧
    (∀ k, mixedDiff k * mixedDiff (k + 1) = 0) ∧
    (∀ (p : ℕ) [Fact p.Prime], bettiOver (ZMod p) mixedRanks mixedDiff 2 ≤ 1) ∧
    bettiOver ℚ mixedRanks mixedDiff 2 +
      torsRank 2 mixedRanks mixedDiff 1 +
      torsRank 3 mixedRanks mixedDiff 2 = 2 := by
  refine ⟨?_, mixedDiff_sq, ?_, ?_⟩
  · intro p q _ _ c d hd k
    unfold torsRank
    have hq := bettiOver_succ_add_ranks ℚ c d hd k
    have hp := matRankOver_zmod_le_rat p (d k)
    have hq' := matRankOver_zmod_le_rat q (d (k + 1))
    omega
  · intro p hp
    have h := mixed_betti_eval (ZMod p)
    by_cases hp2 : p = 2
    · subst hp2
      have hr2 : matRankOver (ZMod 2) (mixedDiff 2) = 1 := by
        apply matRankOver_col_eq_one (ZMod 2) (mixedDiff 2)
        intro h0
        have h10 := entry_eq_zero_of_map_zero h0 ⟨1, by decide⟩ ⟨0, by decide⟩
        have h3 : ((3 : ℕ) : ZMod 2) = 0 := by simpa [mixedDiff] using h10
        have hdvd : 2 ∣ 3 := (ZMod.natCast_eq_zero_iff 3 2).mp h3
        omega
      omega
    · have hr1 : matRankOver (ZMod p) (mixedDiff 1) = 1 := by
        apply matRankOver_row_eq_one (ZMod p) (mixedDiff 1)
        intro h0
        have h00 := entry_eq_zero_of_map_zero h0 ⟨0, by decide⟩ ⟨0, by decide⟩
        have h2 : ((2 : ℕ) : ZMod p) = 0 := by simpa [mixedDiff] using h00
        have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
        have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
        have hge : 2 ≤ p := hp.out.two_le
        omega
      omega
  · unfold torsRank
    have hq := mixed_betti_eval ℚ
    have hr1q : matRankOver ℚ (mixedDiff 1) = 1 := by
      apply matRankOver_row_eq_one ℚ (mixedDiff 1)
      intro h0
      have h00 := entry_eq_zero_of_map_zero h0 ⟨0, by decide⟩ ⟨0, by decide⟩
      simp [mixedDiff] at h00
    have hr2q : matRankOver ℚ (mixedDiff 2) = 1 := by
      apply matRankOver_col_eq_one ℚ (mixedDiff 2)
      intro h0
      have h10 := entry_eq_zero_of_map_zero h0 ⟨1, by decide⟩ ⟨0, by decide⟩
      simp [mixedDiff] at h10
    have hr12 : matRankOver (ZMod 2) (mixedDiff 1) = 0 := by
      apply matRankOver_eq_zero_of_map_zero (ZMod 2) (mixedDiff 1)
      ext i j
      fin_cases i
      fin_cases j <;> decide
    have hr23 : matRankOver (ZMod 3) (mixedDiff 2) = 0 := by
      apply matRankOver_eq_zero_of_map_zero (ZMod 3) (mixedDiff 2)
      ext i j
      fin_cases i <;> fin_cases j <;> decide
    omega

end OMA.P_mo_388747

theorem OMA.solution : type_of% @OMA.S_mo_388747.main :=
  ⟨OMA.P_mo_388747.part1_morse_field,
   OMA.P_mo_388747.part2_dominance,
   OMA.P_mo_388747.part3_benchmarks,
   OMA.P_mo_388747.part4_pitcher⟩
