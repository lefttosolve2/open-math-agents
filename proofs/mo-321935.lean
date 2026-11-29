import OMAStatements.S_mo_321935

-- Proof (Doğa Özden and Claude): the minimum number of balanced partitions of 2n positive reals is C(2n,n)/2.
-- Remove a largest element y; with U the rest, every A ⊆ U with 0 ≤ sum(A) - sum(U\A) < 2·x_a for some a ∈ A
-- gives the balanced partition {A, Aᶜ}. A reverse Littlewood-Offord induction (remove the lightest element,
-- Pascal's rule on ⌈(m + c/z)/2⌉) counts at least C(2n-1, n) such A. Equal numbers attain the bound.

namespace OMA.P321935

open Finset

/-! ### Binomial coefficients with integer lower index -/

/-- `Bc m k = choose m k` for `k ≥ 0`, and `0` for `k < 0`. -/
def Bc (m : ℕ) (k : ℤ) : ℕ := if 0 ≤ k then m.choose k.toNat else 0

theorem Bc_pascal (m : ℕ) (k : ℤ) : Bc (m + 1) k = Bc m k + Bc m (k - 1) := by
  unfold Bc
  rcases lt_trichotomy k 0 with hk | hk | hk
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · subst hk; simp
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = (j : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
    have h1 : ((j : ℤ) + 1).toNat = j + 1 := by omega
    have h2 : ((j : ℤ) + 1 - 1).toNat = j := by omega
    simp only [show (0 : ℤ) ≤ (j : ℤ) + 1 by omega, show (0 : ℤ) ≤ (j : ℤ) + 1 - 1 by omega,
      if_true, h1, h2, Nat.choose_succ_succ]
    ring

theorem choose_succ_le_of_le_two_mul {m j : ℕ} (h : m ≤ 2 * j) :
    m.choose (j + 1) ≤ m.choose j := by
  rcases lt_or_ge m (j + 1) with h' | h'
  · rw [Nat.choose_eq_zero_of_lt h']; exact Nat.zero_le _
  · rw [← Nat.choose_symm h', ← Nat.choose_symm (by omega : j ≤ m)]
    have : m - (j + 1) + 1 = m - j := by omega
    rw [← this]
    apply Nat.choose_le_succ_of_lt_half_left
    omega

theorem choose_le_succ_of_two_mul_le {m j : ℕ} (h : 2 * j + 1 ≤ m) :
    m.choose j ≤ m.choose (j + 1) := by
  rcases lt_or_eq_of_le h with h' | h'
  · exact Nat.choose_le_succ_of_lt_half_left (by omega)
  · subst h'; rw [Nat.choose_symm_half]

theorem Bc_anti {m : ℕ} {a b : ℤ} (hm : (m : ℤ) ≤ 2 * a) (hab : a ≤ b) : Bc m b ≤ Bc m a := by
  unfold Bc
  have ha : 0 ≤ a := by omega
  simp only [ha, show 0 ≤ b by omega, if_true]
  obtain ⟨a', rfl⟩ : ∃ a' : ℕ, a = a' := ⟨a.toNat, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b' : ℕ, b = b' := ⟨b.toNat, by omega⟩
  simp only [Int.toNat_natCast]
  have hm' : m ≤ 2 * a' := by omega
  have hab' : a' ≤ b' := by omega
  clear hm hab ha
  induction b', hab' using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    exact (choose_succ_le_of_le_two_mul (by omega)).trans ih

theorem Bc_mono {m : ℕ} {a b : ℤ} (hm : 2 * b ≤ (m : ℤ) + 1) (hab : a ≤ b) : Bc m a ≤ Bc m b := by
  unfold Bc
  by_cases ha : 0 ≤ a
  · simp only [ha, show 0 ≤ b by omega, if_true]
    obtain ⟨a', rfl⟩ : ∃ a' : ℕ, a = a' := ⟨a.toNat, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b' : ℕ, b = b' := ⟨b.toNat, by omega⟩
    simp only [Int.toNat_natCast]
    have hm' : 2 * b' ≤ m + 1 := by omega
    have hab' : a' ≤ b' := by omega
    clear hm hab ha
    induction b', hab' using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      exact (ih (by omega)).trans (choose_le_succ_of_two_mul_le (by omega))
  · simp [ha]

/-- The index `⌈(m + c/z)/2⌉`. -/
noncomputable def K (m : ℕ) (c z : ℝ) : ℤ := ⌈((m : ℝ) + c / z) / 2⌉

theorem K_plus {m : ℕ} {c w : ℝ} (hw : 0 < w) : K m (c + w) w = K (m + 1) c w := by
  unfold K
  congr 1
  have : (c + w) / w = c / w + 1 := by field_simp
  rw [this]; push_cast; ring

theorem K_minus {m : ℕ} {c w : ℝ} (hw : 0 < w) : K m (c - w) w = K (m + 1) c w - 1 := by
  unfold K
  rw [← Int.ceil_sub_one]
  congr 1
  have : (c - w) / w = c / w - 1 := by field_simp
  rw [this]; push_cast; ring

theorem K_mono {m : ℕ} {c z w : ℝ} (hz : 0 < z) (hzw : z ≤ w) :
    Bc m (K m c z) ≤ Bc m (K m c w) := by
  have hw : 0 < w := hz.trans_le hzw
  rcases le_or_gt 0 c with hc | hc
  · apply Bc_anti
    · have h1 : ((m : ℝ) + c / w) / 2 ≤ (K m c w : ℝ) := Int.le_ceil _
      have h2 : 0 ≤ c / w := div_nonneg hc hw.le
      have : (m : ℝ) ≤ 2 * (K m c w : ℝ) := by linarith
      exact_mod_cast this
    · unfold K
      apply Int.ceil_mono
      have : c / w ≤ c / z := div_le_div_of_nonneg_left hc hz hzw
      linarith
  · apply Bc_mono
    · have h1 : (K m c w : ℝ) < ((m : ℝ) + c / w) / 2 + 1 := Int.ceil_lt_add_one _
      have h2 : c / w < 0 := div_neg_of_neg_of_pos hc hw
      have : 2 * (K m c w : ℝ) < (m : ℝ) + 2 := by linarith
      have : 2 * K m c w < (m : ℤ) + 2 := by exact_mod_cast this
      omega
    · unfold K
      apply Int.ceil_mono
      have : c / z ≤ c / w := by
        rw [div_le_div_iff₀ hz hw]; nlinarith
      linarith

theorem Bc_le_one {m : ℕ} {k : ℤ} (hk : k ≤ 0) : Bc m k ≤ 1 := by
  unfold Bc
  split_ifs with h
  · have : k.toNat = 0 := by omega
    simp [this]
  · exact Nat.zero_le _

section
variable {ι : Type*} [DecidableEq ι] (w : ι → ℝ)

/-- `sum(A) - sum(U \ A)`. -/
noncomputable def gg (U A : Finset ι) : ℝ := ∑ i ∈ A, w i - ∑ i ∈ U \ A, w i

/-- Subsets `A ⊆ U` with `c ≤ gg U A` such that `A = ∅` or removing some element `a` of `A`
from `A` to the other side drops the difference below `c`. -/
noncomputable def TT (U : Finset ι) (c : ℝ) : Finset (Finset ι) := by
  classical
  exact U.powerset.filter (fun A => c ≤ gg w U A ∧ (A = ∅ ∨ ∃ a ∈ A, gg w U A - 2 * w a < c))

theorem mem_TT {U A : Finset ι} {c : ℝ} :
    A ∈ TT w U c ↔ A ⊆ U ∧ c ≤ gg w U A ∧ (A = ∅ ∨ ∃ a ∈ A, gg w U A - 2 * w a < c) := by
  unfold TT; simp [mem_filter]

theorem gg_erase_of_not {U A : Finset ι} {e : ι} (he : e ∈ U) (hA : A ⊆ U.erase e) :
    gg w U A = gg w (U.erase e) A - w e := by
  have heA : e ∉ A := fun h => by simpa using hA h
  have hs : U \ A = insert e ((U.erase e) \ A) := by
    ext x; by_cases hx : x = e
    · subst hx; simp [heA, he]
    · simp [hx]
  unfold gg
  rw [hs, sum_insert (by simp)]
  ring

theorem gg_erase_ins {U A : Finset ι} {e : ι} (hA : A ⊆ U.erase e) :
    gg w U (insert e A) = gg w (U.erase e) A + w e := by
  have heA : e ∉ A := fun h => by simpa using hA h
  have hs : U \ insert e A = (U.erase e) \ A := by
    ext x; by_cases hx : x = e
    · subst hx; simp
    · simp [hx]
  unfold gg
  rw [hs, sum_insert heA]
  ring

theorem gg_empty (U : Finset ι) : gg w U ∅ = -∑ i ∈ U, w i := by
  simp [gg]

theorem TT_rec {U : Finset ι} {e : ι} {c : ℝ} (he : e ∈ U)
    (hc : -(∑ i ∈ U, w i) < c) :
    (TT w (U.erase e) (c + w e)).card + (TT w (U.erase e) (c - w e)).card ≤ (TT w U c).card := by
  set U' := U.erase e
  have hinj : Set.InjOn (insert e) (TT w U' (c - w e) : Set (Finset ι)) := by
    intro A hA B hB h
    have hA' : e ∉ A := fun h' => by
      have := ((mem_TT w).1 hA).1 h'; simp [U'] at this
    have hB' : e ∉ B := fun h' => by
      have := ((mem_TT w).1 hB).1 h'; simp [U'] at this
    have := congrArg (fun s => Finset.erase s e) h
    simpa [erase_insert hA', erase_insert hB'] using this
  rw [← card_image_of_injOn hinj, ← card_union_of_disjoint]
  · apply card_le_card
    intro A hA
    rcases mem_union.1 hA with hA | hA
    · obtain ⟨hsub, h1, h2⟩ := (mem_TT w).1 hA
      have hg := gg_erase_of_not w he hsub
      refine (mem_TT w).2 ⟨hsub.trans (erase_subset _ _), by linarith, ?_⟩
      rcases h2 with h2 | ⟨a, ha, h2⟩
      · exact Or.inl h2
      · exact Or.inr ⟨a, ha, by linarith⟩
    · obtain ⟨B, hB, rfl⟩ := mem_image.1 hA
      obtain ⟨hsub, h1, h2⟩ := (mem_TT w).1 hB
      have hg := gg_erase_ins w (U := U) hsub
      refine (mem_TT w).2 ⟨insert_subset he (hsub.trans (erase_subset _ _)), by linarith, ?_⟩
      right
      rcases h2 with h2 | ⟨a, ha, h2⟩
      · subst h2
        refine ⟨e, mem_insert_self _ _, ?_⟩
        have h0 := gg_empty w U'
        have hS : w e + ∑ i ∈ U', w i = ∑ i ∈ U, w i := add_sum_erase U w he
        linarith
      · exact ⟨a, mem_insert_of_mem ha, by linarith⟩
  · rw [disjoint_left]
    intro A hA hA2
    obtain ⟨B, -, rfl⟩ := mem_image.1 hA2
    have := ((mem_TT w).1 hA).1 (mem_insert_self e B)
    simp [U'] at this

theorem empty_mem_TT {U : Finset ι} {c : ℝ} (hc : c ≤ -∑ i ∈ U, w i) : ∅ ∈ TT w U c := by
  rw [mem_TT, gg_empty]; exact ⟨empty_subset _, hc, Or.inl rfl⟩

theorem main_bound (m : ℕ) : ∀ (U : Finset ι), U.card = m → ∀ z : ℝ, 0 < z →
    (∀ i ∈ U, z ≤ w i) → ∀ c : ℝ, Bc m (K m c z) ≤ (TT w U c).card := by
  induction m with
  | zero =>
    intro U hU z hz _ c
    rw [card_eq_zero] at hU; subst hU
    rcases le_or_gt c 0 with hc | hc
    · have h1 : Bc 0 (K 0 c z) ≤ 1 := by
        apply Bc_le_one; unfold K; rw [Int.ceil_le]
        have : c / z ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc hz.le
        push_cast; linarith
      refine h1.trans (one_le_card.2 ⟨∅, empty_mem_TT w (by simpa using hc)⟩)
    · have hK : 1 ≤ K 0 c z := by
        unfold K; rw [Int.one_le_ceil_iff]
        have : 0 < c / z := div_pos hc hz
        push_cast; linarith
      unfold Bc; rw [if_pos (by omega), Nat.choose_eq_zero_of_lt (by omega)]
      exact Nat.zero_le _
  | succ m ih =>
    intro U hU z hz hzU c
    have hne : U.Nonempty := by rw [← card_pos]; omega
    obtain ⟨e, he, hmin⟩ := exists_min_image U w hne
    have hze : z ≤ w e := hzU e he
    have hwe : 0 < w e := hz.trans_le hze
    refine (K_mono hz hze).trans ?_
    have hS : (U.card : ℝ) * w e ≤ ∑ i ∈ U, w i := by
      have := card_nsmul_le_sum U w (w e) hmin
      simpa [nsmul_eq_mul] using this
    rw [hU] at hS
    rcases le_or_gt c (-∑ i ∈ U, w i) with hc | hc
    · have h1 : Bc (m + 1) (K (m + 1) c (w e)) ≤ 1 := by
        apply Bc_le_one; unfold K; rw [Int.ceil_le]
        have : c / w e ≤ -((m + 1 : ℕ) : ℝ) := by
          rw [div_le_iff₀ hwe]; push_cast at hS ⊢; linarith
        push_cast at this ⊢; linarith
      exact h1.trans (one_le_card.2 ⟨∅, empty_mem_TT w hc⟩)
    · have hU' : (U.erase e).card = m := by rw [card_erase_of_mem he, hU]; rfl
      have hlow : ∀ i ∈ U.erase e, w e ≤ w i := fun i hi => hmin i (mem_of_mem_erase hi)
      have i1 := ih (U.erase e) hU' (w e) hwe hlow (c + w e)
      have i2 := ih (U.erase e) hU' (w e) hwe hlow (c - w e)
      rw [K_plus hwe] at i1
      rw [K_minus hwe] at i2
      rw [Bc_pascal]
      exact (Nat.add_le_add i1 i2).trans (TT_rec w he hc)

end

end OMA.P321935

namespace OMA.P321935
open Finset OMA.S_mo_321935

theorem mem_bp {m : ℕ} (x : Fin m → ℝ) (P : Finset (Finset (Fin m))) :
    P ∈ balancedPartitions x ↔ ∃ A, IsBalanced x A ∧ ({A, Aᶜ} : Finset (Finset (Fin m))) = P := by
  unfold balancedPartitions; simp

theorem choose_half (n : ℕ) (hn : 1 ≤ n) : (2 * n).choose n / 2 = (2 * n - 1).choose n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
  have h3 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [h3, h2, Nat.choose_succ_succ, Nat.choose_symm_half]
  omega

theorem lower {n : ℕ} (hn : 1 ≤ n) (x : Fin (2 * n) → ℝ) (hx : ∀ i, 0 < x i) :
    (2 * n - 1).choose n ≤ (balancedPartitions x).card := by
  have hne : (univ : Finset (Fin (2 * n))).Nonempty := univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩
  obtain ⟨y, -, hy⟩ := exists_max_image univ x hne
  obtain ⟨j, -, hj⟩ := exists_min_image univ x hne
  set U := (univ : Finset (Fin (2 * n))).erase y
  have hUc : U.card = 2 * n - 1 := by simp [U, card_erase_of_mem]
  have hb := main_bound x (2 * n - 1) U hUc (x j) (hx j) (fun i _ => hj i (mem_univ _)) 0
  have hK : K (2 * n - 1) 0 (x j) = n := by
    unfold K; rw [Int.ceil_eq_iff]
    have : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [this, zero_div]; push_cast; constructor <;> linarith
  rw [hK] at hb
  have hbc : Bc (2 * n - 1) (n : ℤ) = (2 * n - 1).choose n := by simp [Bc]
  rw [hbc] at hb
  refine hb.trans ?_
  have hUpos : 0 < ∑ i ∈ U, x i := by
    apply sum_pos (fun i _ => hx i)
    rw [← card_pos, hUc]; omega
  have hinj : Set.InjOn (fun A : Finset (Fin (2 * n)) => ({A, Aᶜ} : Finset (Finset (Fin (2 * n)))))
      (TT x U 0 : Set (Finset (Fin (2 * n)))) := by
    intro A hA B hB h
    have hyA : y ∉ A := fun h' => by have := ((mem_TT x).1 hA).1 h'; simp [U] at this
    have hyB : y ∉ B := fun h' => by have := ((mem_TT x).1 hB).1 h'; simp [U] at this
    have : A ∈ ({B, Bᶜ} : Finset (Finset (Fin (2 * n)))) := by
      simp only at h; rw [← h]; simp
    rcases mem_insert.1 this with h1 | h1
    · exact h1
    · rw [mem_singleton] at h1; subst h1; simp at hyA; exact absurd hyA hyB
  rw [← card_image_of_injOn hinj]
  apply card_le_card
  intro P hP
  obtain ⟨A, hA, rfl⟩ := mem_image.1 hP
  rw [mem_bp]
  refine ⟨A, ?_, rfl⟩
  obtain ⟨hsub, h0, h2⟩ := (mem_TT x).1 hA
  have hyA : y ∉ A := fun h' => by have := hsub h'; simp [U] at this
  rcases h2 with h2 | ⟨a, ha, h2⟩
  · subst h2; rw [gg_empty] at h0; linarith
  have hAne : A.Nonempty := ⟨a, ha⟩
  have hBne : Aᶜ.Nonempty := ⟨y, by simpa using hyA⟩
  have hsupB : Aᶜ.sup' hBne x = x y :=
    le_antisymm (sup'_le _ _ fun i _ => hy i (mem_univ _)) (le_sup' x (by simpa using hyA))
  have hsupA : x a ≤ A.sup' hAne x := le_sup' x ha
  have hay : x a ≤ x y := hy a (mem_univ _)
  have hsum1 : ∑ i ∈ U \ A, x i = ∑ i ∈ U, x i - ∑ i ∈ A, x i := by
    rw [eq_sub_iff_add_eq, sum_sdiff hsub]
  have hsum2 : ∑ i ∈ Aᶜ, x i = x y + ∑ i ∈ U, x i - ∑ i ∈ A, x i := by
    have e1 : ∑ i ∈ Aᶜ, x i = ∑ i, x i - ∑ i ∈ A, x i := by
      rw [eq_sub_iff_add_eq, add_comm, sum_add_sum_compl]
    have e2 : ∑ i, x i = x y + ∑ i ∈ U, x i := (add_sum_erase univ x (mem_univ y)).symm
    rw [e1, e2]
  have hg : gg x U A = ∑ i ∈ A, x i - (∑ i ∈ U, x i - ∑ i ∈ A, x i) := by
    unfold gg; rw [hsum1]
  refine ⟨hAne, hBne, ?_, ?_⟩
  · rw [hsupB, hsum2]; linarith
  · rw [hsum2]; linarith

theorem ones_balanced {n : ℕ} (A : Finset (Fin (2 * n))) (h : IsBalanced (fun _ => (1 : ℝ)) A) :
    A.card = n := by
  obtain ⟨hA, hB, h1, h2⟩ := h
  have s1 : A.sup' hA (fun _ => (1 : ℝ)) = 1 := sup'_const hA 1
  have s2 : Aᶜ.sup' hB (fun _ => (1 : ℝ)) = 1 := sup'_const hB 1
  rw [s1] at h2; rw [s2] at h1
  simp only [sum_const, nsmul_eq_mul, mul_one, card_compl, Fintype.card_fin] at h1 h2
  have hle : A.card ≤ 2 * n := by simpa using card_le_univ A
  rw [Nat.cast_sub hle] at h1 h2
  push_cast at h1 h2
  have a1 : (2 * (n : ℝ)) ≤ 2 * A.card + 1 := by linarith
  have a2 : 2 * (A.card : ℝ) ≤ 2 * n + 1 := by linarith
  have b1 : 2 * n ≤ 2 * A.card + 1 := by exact_mod_cast a1
  have b2 : 2 * A.card ≤ 2 * n + 1 := by exact_mod_cast a2
  omega

theorem upper_ones {n : ℕ} (hn : 1 ≤ n) :
    (balancedPartitions (fun _ : Fin (2 * n) => (1 : ℝ))).card ≤ (2 * n - 1).choose n := by
  set y0 : Fin (2 * n) := ⟨0, by omega⟩
  have hsub : balancedPartitions (fun _ : Fin (2 * n) => (1 : ℝ)) ⊆
      ((univ.erase y0).powersetCard n).image fun A => ({A, Aᶜ} : Finset (Finset (Fin (2 * n)))) := by
    intro P hP
    obtain ⟨A, hA, rfl⟩ := (mem_bp _ P).1 hP
    have hc := ones_balanced A hA
    rw [mem_image]
    by_cases hy : y0 ∈ A
    · refine ⟨Aᶜ, ?_, ?_⟩
      · rw [mem_powersetCard]
        refine ⟨fun i hi => ?_, ?_⟩
        · rw [mem_erase]; refine ⟨?_, mem_univ _⟩
          rintro rfl; simp [hy] at hi
        · rw [card_compl, Fintype.card_fin]; omega
      · simp only [compl_compl]; exact pair_comm _ _
    · refine ⟨A, ?_, rfl⟩
      rw [mem_powersetCard]
      refine ⟨fun i hi => ?_, hc⟩
      rw [mem_erase]; refine ⟨?_, mem_univ _⟩
      rintro rfl; exact hy hi
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [card_powersetCard, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

theorem solution_main (n : ℕ) (hn : 1 ≤ n) :
    IsLeast {k | ∃ x : Fin (2 * n) → ℝ, (∀ i, 0 < x i) ∧ (balancedPartitions x).card = k}
      ((2 * n).choose n / 2) := by
  rw [choose_half n hn]
  refine ⟨⟨fun _ => 1, fun _ => one_pos, ?_⟩, ?_⟩
  · exact le_antisymm (upper_ones hn) (lower hn _ fun _ => one_pos)
  · rintro k ⟨x, hx, rfl⟩
    exact lower hn x hx

end OMA.P321935

theorem OMA.solution : type_of% @OMA.S_mo_321935.main := OMA.P321935.solution_main
