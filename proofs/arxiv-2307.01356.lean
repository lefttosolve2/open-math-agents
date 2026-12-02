import OMAStatements.S_arxiv_2307_01356
import Mathlib

namespace OMA.S_arxiv_2307_01356

private lemma sum_subset_weights (k : ℕ) (p : ℝ) :
    ∑ s : Finset (Fin k), p ^ s.card * (1 - p) ^ (k - s.card) = 1 := by
  have h1 : (∏ _j : Fin k, (p + (1 - p))) = 1 := by simp
  rw [Finset.prod_add] at h1
  refine Eq.trans ?_ h1
  have hpow : (Finset.univ : Finset (Finset (Fin k))) = Finset.univ.powerset := by
    ext s; simp
  rw [hpow]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ, Fintype.card_fin]

private lemma sum_nonempty_weights (k : ℕ) (p : ℝ) :
    ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin k) => s.Nonempty),
      p ^ s.card * (1 - p) ^ (k - s.card) = 1 - (1 - p) ^ k := by
  have htot := sum_subset_weights k p
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Finset (Fin k)))
    (fun s => p ^ s.card * (1 - p) ^ (k - s.card)) (Finset.mem_univ (∅ : Finset (Fin k)))
  have heq : Finset.univ.erase (∅ : Finset (Fin k)) =
      Finset.univ.filter (fun s : Finset (Fin k) => s.Nonempty) := by
    ext s
    simp [Finset.mem_erase, Finset.nonempty_iff_ne_empty]
  rw [heq] at hsplit
  simp only [Finset.card_empty, pow_zero, one_mul, Nat.sub_zero] at hsplit
  linarith

private lemma main_proof : ∀ (k n : ℕ) (p : ℝ), 0 < p → p ≤ 1 → ∀ A : Finset (Fin n → Fin k),
    (A.card : ℝ) / (k : ℝ) ^ n ≤ muP n k p (upClosure (embed A)) / (1 - (1 - p) ^ k) ^ n := by
  intro k n p hp hp1 A
  by_cases hk : k = 0
  · subst hk
    cases n with
    | zero =>
      have hAcard : A.card = 0 ∨ A.card = 1 := by
        have hle : A.card ≤ Fintype.card (Fin 0 → Fin 0) := Finset.card_le_univ A
        simp at hle
        omega
      rcases hAcard with h0 | h1
      · rw [h0]
        simp only [Nat.cast_zero, pow_zero, div_one]
        unfold muP
        exact Finset.sum_nonneg fun x _ => mul_nonneg (pow_nonneg hp.le _) (pow_nonneg (by linarith) _)
      · obtain ⟨z, hz⟩ := Finset.card_eq_one.1 h1
        have hmem : (fun i : Fin 0 => ({z i} : Finset (Fin 0))) ∈ upClosure (embed A) := by
          simp only [upClosure, embed, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun i => {z i}, ⟨z, by rw [hz]; simp, rfl⟩, fun i => subset_rfl⟩
        have hle : (1 : ℝ) ≤ muP 0 0 p (upClosure (embed A)) := by
          unfold muP
          have hsub : ({fun i : Fin 0 => ({z i} : Finset (Fin 0))} : Finset _) ⊆ upClosure (embed A) :=
            Finset.singleton_subset_iff.2 hmem
          have hnn : ∀ x ∈ upClosure (embed A),
              0 ≤ p ^ (∑ i : Fin 0, (x i).card) * (1 - p) ^ (0 * 0 - ∑ i : Fin 0, (x i).card) :=
            fun x _ => mul_nonneg (pow_nonneg hp.le _) (pow_nonneg (by linarith) _)
          have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => hnn x hx)
          simpa using this
        rw [h1]
        simpa using hle
    | succ n' =>
      have hA0 : A = ∅ := by
        ext z
        exact (z ⟨0, Nat.succ_pos n'⟩).elim0
      rw [hA0]
      simp [muP, embed, upClosure]
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    have hkn_pos : 0 < (k : ℝ) ^ n := pow_pos (Nat.cast_pos.2 hkpos) n
    have h1mp_lt : (1 - p) ^ k < 1 := by
      have h1 : 0 ≤ 1 - p := by linarith
      have h2 : 1 - p < 1 := by linarith
      exact pow_lt_one₀ h1 h2 hk
    have hq_pos : 0 < (1 - (1 - p) ^ k) ^ n := pow_pos (sub_pos.2 h1mp_lt) n
    let w : (Fin n → Finset (Fin k)) → ℝ := fun x =>
      p ^ (∑ i, (x i).card) * (1 - p) ^ (n * k - ∑ i, (x i).card)
    have hw_nn : ∀ x, 0 ≤ w x := fun x =>
      mul_nonneg (pow_nonneg hp.le _) (pow_nonneg (by linarith) _)
    have hw_prod : ∀ x : Fin n → Finset (Fin k),
        w x = ∏ i : Fin n, (p ^ (x i).card * (1 - p) ^ (k - (x i).card)) := by
      intro x
      dsimp only [w]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
      congr 2
      have hle : ∀ i : Fin n, (x i).card ≤ k := fun i => by
        simpa [Fintype.card_fin] using Finset.card_le_univ (x i)
      have hsum_add : (∑ i : Fin n, (k - (x i).card)) + (∑ i : Fin n, (x i).card) = n * k := by
        rw [← Finset.sum_add_distrib]
        have : ∀ i : Fin n, (k - (x i).card) + (x i).card = k := fun i => Nat.sub_add_cancel (hle i)
        simp_rw [this]
        simp
      omega
    let S1 : Finset (Fin n → Finset (Fin k)) := Finset.univ.filter (fun x => ∀ i, (x i).Nonempty)
    have hS1_sum : ∑ x ∈ S1, w x = (1 - (1 - p) ^ k) ^ n := by
      have hS1_pi : S1 = Fintype.piFinset (fun _ : Fin n =>
          Finset.univ.filter (fun s : Finset (Fin k) => s.Nonempty)) := by
        ext x
        simp [S1, Fintype.mem_piFinset]
      rw [hS1_pi]
      simp_rw [hw_prod]
      rw [← Finset.sum_pow', sum_nonempty_weights]
    let fz : (Fin n → Fin k) → ℝ := fun z =>
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Finset (Fin k) => ∀ i, z i ∈ x i),
        w x / (∏ i : Fin n, ((x i).card : ℝ))
    have hfz_const : ∀ z1 z2 : Fin n → Fin k, fz z1 = fz z2 := by
      intro z1 z2
      let σ : Fin n → Equiv.Perm (Fin k) := fun i => Equiv.swap (z1 i) (z2 i)
      let g : (Fin n → Finset (Fin k)) → (Fin n → Finset (Fin k)) :=
        fun x i => (x i).map (σ i).toEmbedding
      have hg_inv : ∀ x, g (g x) = x := by
        intro x; ext i a
        simp only [g, Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨b, ⟨c, hc, rfl⟩, rfl⟩
          simpa [σ] using hc
        · intro ha
          exact ⟨σ i a, ⟨a, ha, rfl⟩, by simp [σ]⟩
      refine Finset.sum_bij (fun x _ => g x) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        intro i
        simp only [g, Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨z1 i, hx i, by simp [σ]⟩
      · intro x1 _ x2 _ h
        have := congrArg g h
        simpa [hg_inv] using this
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨g y, ?_, hg_inv y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro i
        simp only [g, Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨z2 i, hy i, by simp [σ]⟩
      · intro x _
        have hcard : ∀ i : Fin n, (g x i).card = (x i).card := fun i => Finset.card_map _
        simp only [w, hcard]
    let z0 : Fin n → Fin k := fun _ => ⟨0, hkpos⟩
    have hsum_all : (k : ℝ) ^ n * fz z0 = (1 - (1 - p) ^ k) ^ n := by
      have h1 : (k : ℝ) ^ n * fz z0 = ∑ z : Fin n → Fin k, fz z := by
        simp_rw [hfz_const _ z0]
        simp [Finset.sum_const, Fintype.card_fin]
      rw [h1]
      dsimp only [fz]
      have hswap : (∑ z : Fin n → Fin k,
          ∑ x ∈ Finset.univ.filter (fun x : Fin n → Finset (Fin k) => ∀ i, z i ∈ x i),
            w x / (∏ i : Fin n, ((x i).card : ℝ))) =
          ∑ x : Fin n → Finset (Fin k),
            ((Finset.univ.filter (fun z : Fin n → Fin k => ∀ i, z i ∈ x i)).card : ℝ) *
              (w x / (∏ i : Fin n, ((x i).card : ℝ))) := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hswap, ← hS1_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hpi : Finset.univ.filter (fun z : Fin n → Fin k => ∀ i, z i ∈ x i) = Fintype.piFinset x := by
        ext z; simp [Fintype.mem_piFinset]
      rw [hpi, Fintype.card_piFinset, Nat.cast_prod]
      by_cases hx : ∀ i, (x i).Nonempty
      · rw [if_pos hx]
        have hne : (∏ i : Fin n, ((x i).card : ℝ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (Finset.card_pos.2 (hx i)).ne'
        exact mul_div_cancel₀ _ hne
      · rw [if_neg hx]
        push Not at hx
        rcases hx with ⟨i0, hi0⟩
        have h0 : (x i0).card = 0 := Finset.card_eq_zero.2 hi0
        have hprod0 : (∏ i : Fin n, ((x i).card : ℝ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [h0])
        rw [hprod0, zero_mul]
    have hsum_A : (A.card : ℝ) * fz z0 ≤ muP n k p (upClosure (embed A)) := by
      have h1 : (A.card : ℝ) * fz z0 = ∑ z ∈ A, fz z := by
        simp_rw [hfz_const _ z0]
        simp [Finset.sum_const]
      rw [h1]
      dsimp only [fz]
      have hswap : (∑ z ∈ A,
          ∑ x ∈ Finset.univ.filter (fun x : Fin n → Finset (Fin k) => ∀ i, z i ∈ x i),
            w x / (∏ i : Fin n, ((x i).card : ℝ))) =
          ∑ x : Fin n → Finset (Fin k),
            ((A.filter (fun z => ∀ i, z i ∈ x i)).card : ℝ) *
              (w x / (∏ i : Fin n, ((x i).card : ℝ))) := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hswap]
      unfold muP
      rw [upClosure, Finset.sum_filter]
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hx : ∃ y ∈ embed A, ∀ i, y i ⊆ x i
      · rw [if_pos hx]
        have hsub : A.filter (fun z => ∀ i, z i ∈ x i) ⊆ Fintype.piFinset x := by
          intro z hz
          exact Fintype.mem_piFinset.2 (Finset.mem_filter.1 hz).2
        have hcle : ((A.filter (fun z => ∀ i, z i ∈ x i)).card : ℝ) ≤
            ∏ i : Fin n, ((x i).card : ℝ) := by
          have := Finset.card_le_card hsub
          rw [Fintype.card_piFinset] at this
          exact_mod_cast this
        have hpos : 0 < ∏ i : Fin n, ((x i).card : ℝ) := by
          rcases hx with ⟨y, hy, hyx⟩
          rcases Finset.mem_image.1 hy with ⟨z, _, rfl⟩
          exact Finset.prod_pos fun i _ =>
            Nat.cast_pos.2 (Finset.card_pos.2 ⟨z i, hyx i (Finset.mem_singleton_self _)⟩)
        have hdiv_le : ((A.filter (fun z => ∀ i, z i ∈ x i)).card : ℝ) /
            (∏ i : Fin n, ((x i).card : ℝ)) ≤ 1 := (div_le_one hpos).2 hcle
        have hrew : ((A.filter (fun z => ∀ i, z i ∈ x i)).card : ℝ) *
            (w x / (∏ i : Fin n, ((x i).card : ℝ))) =
            (((A.filter (fun z => ∀ i, z i ∈ x i)).card : ℝ) /
              (∏ i : Fin n, ((x i).card : ℝ))) * w x := by ring
        rw [hrew]
        exact mul_le_of_le_one_left (hw_nn x) hdiv_le
      · rw [if_neg hx]
        have hempty : A.filter (fun z => ∀ i, z i ∈ x i) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro z hz
          rcases Finset.mem_filter.1 hz with ⟨hzA, hzx⟩
          apply hx
          refine ⟨fun i => {z i}, Finset.mem_image.2 ⟨z, hzA, rfl⟩, fun i => ?_⟩
          exact Finset.singleton_subset_iff.2 (hzx i)
        rw [hempty]
        simp
    have hfz_eq : fz z0 = (1 - (1 - p) ^ k) ^ n / (k : ℝ) ^ n := by
      rw [eq_div_iff hkn_pos.ne', mul_comm]
      exact hsum_all
    rw [hfz_eq] at hsum_A
    rw [div_le_div_iff₀ hkn_pos hq_pos]
    have hmul := mul_le_mul_of_nonneg_right hsum_A hkn_pos.le
    have hlhs : (A.card : ℝ) * ((1 - (1 - p) ^ k) ^ n / (k : ℝ) ^ n) * (k : ℝ) ^ n =
        (A.card : ℝ) * (1 - (1 - p) ^ k) ^ n := by
      field_simp [hkn_pos.ne']
    linarith

end OMA.S_arxiv_2307_01356

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_01356.main := OMA.S_arxiv_2307_01356.main_proof
