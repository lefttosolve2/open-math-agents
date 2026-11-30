import OMAStatements.S_mo_406928
import Mathlib

open Finset
namespace SubgroupCounting
variable {G : Type*} [Group G] [Fintype G]
private noncomputable def fam (n : ℕ) (K : Subgroup G) : Finset (Subgroup G) := by
  classical exact univ.filter (fun H => K ≤ H ∧ H.index = n)
private lemma memfam {H K : Subgroup G} {n : ℕ} : H ∈ fam n K ↔ K ≤ H ∧ H.index = n := by classical simp [fam]
private lemma smaller {K H : Subgroup G} (h : K < H) : Nat.card K < Nat.card H := by
  classical
  change (K : Set G).ncard < (H : Set G).ncard
  exact Set.ncard_lt_ncard (show (K : Set G) ⊂ (H : Set G) from h)
private lemma double {K H : Subgroup G} (hlt : K < H) : 2 * Nat.card K ≤ Nat.card H := by
  obtain ⟨q,hq⟩ := Subgroup.card_dvd_of_le hlt.le
  have h := smaller hlt
  have : 2 ≤ q := by by_contra! hq'; interval_cases q <;> simp_all
  rw [hq, mul_comm]; gcongr
private lemma bound (n h : ℕ) (hn : 0 < n) (hsize : Nat.card G = n*h) (d : ℕ) (K : Subgroup G)
    (hd : h ≤ 2^d * Nat.card K) : (fam n K).card ≤ (2*n)^d := by
  classical
  have nH {H : Subgroup G} (hH : H.index = n) : Nat.card H = h := by
    have he := H.index_mul_card; rw [hH,hsize] at he; exact Nat.eq_of_mul_eq_mul_left hn he
  by_cases hK : h ≤ Nat.card K
  · have sub : fam n K ⊆ {K} := by
      intro H hh; obtain ⟨hle,hi⟩ := memfam.mp hh
      have hc := nH hi; have he : K = H := by by_contra ne; have := smaller (lt_of_le_of_ne hle ne); omega
      simp [he]
    have := Finset.card_le_card sub; simp only [card_singleton] at this
    exact this.trans (Nat.one_le_pow _ _ (by omega))
  induction d generalizing K with
  | zero => simp only [pow_zero,one_mul] at hd; omega
  | succ d ih =>
    let r := fun (H : Subgroup G) (x : G) => x ∈ H ∧ x ∉ K
    have hh1 (H) (hh : H ∈ fam n K) : h - Nat.card K ≤ (univ.bipartiteAbove r H).card := by
      obtain ⟨hle,hi⟩ := memfam.mp hh
      have he : univ.bipartiteAbove r H = (H : Set G).toFinset \ (K : Set G).toFinset := by ext; simp [r]
      rw [he, card_sdiff_of_subset (by simpa using hle : (K : Set G).toFinset ⊆ (H : Set G).toFinset)]
      simp [Set.toFinset_card, ← Nat.card_eq_fintype_card, nH hi]
    have hh2 (x : G) (_ : x ∈ univ) : ((fam n K).bipartiteBelow r x).card ≤ (2*n)^d := by
      by_cases hx : x ∈ K
      · have he : (fam n K).bipartiteBelow r x = ∅ := by ext; simp [r,hx]
        simp [he]
      let L := K ⊔ Subgroup.closure ({x} : Set G)
      have hL : K < L := lt_of_le_of_ne le_sup_left (by intro he; apply hx; rw [he]; exact (le_sup_right : Subgroup.closure ({x} : Set G) ≤ L) (Subgroup.subset_closure (by simp)))
      have sub : (fam n K).bipartiteBelow r x ⊆ fam n L := by
        intro H hh; obtain ⟨hh,hhx,_⟩ : H ∈ fam n K ∧ x ∈ H ∧ x ∉ K := Finset.mem_filter.mp hh; obtain ⟨hle,hi⟩ := memfam.mp hh
        exact memfam.mpr ⟨sup_le hle (by rw [Subgroup.closure_le]; exact Set.singleton_subset_iff.mpr hhx),hi⟩
      apply (card_le_card sub).trans
      by_cases hlarge : h ≤ Nat.card L
      · have sub' : fam n L ⊆ {L} := by
          intro H hh; obtain ⟨hle,hi⟩ := memfam.mp hh
          have hc := nH hi; have he : L = H := by by_contra ne; have := smaller (lt_of_le_of_ne hle ne); omega
          simp [he]
        exact (card_le_card sub').trans (by simpa using Nat.one_le_pow d (2*n) (by omega))
      · apply ih L _ hlarge
        rw [pow_succ] at hd
        exact hd.trans (by have := Nat.mul_le_mul_left (2^d) (double hL); simpa only [mul_assoc] using this)
    have inc := Finset.card_mul_le_card_mul r hh1 hh2
    rw [card_univ, ← Nat.card_eq_fintype_card, hsize] at inc
    by_cases emp : (fam n K).Nonempty
    · obtain ⟨H,hh⟩ := emp; obtain ⟨hle,hi⟩ := memfam.mp hh
      have hc := nH hi; have hlt : K < H := lt_of_le_of_ne hle (by rintro rfl; omega)
      have hhalf := double hlt
      have hsub : h ≤ 2 * (h - Nat.card K) := by omega
      have pos : 0 < h := by omega
      apply Nat.le_of_mul_le_mul_right _ pos
      calc (fam n K).card * h ≤ (fam n K).card * (2*(h-Nat.card K)) := Nat.mul_le_mul_left _ hsub
           _ = 2 * ((fam n K).card * (h-Nat.card K)) := by ring
           _ ≤ 2 * ((n*h)*(2*n)^d) := Nat.mul_le_mul_left _ inc
           _ = (2*n)^(d+1) * h := by ring
    · simp [Finset.not_nonempty_iff_eq_empty.mp emp]
end SubgroupCounting

theorem OMA.solution : type_of% @OMA.S_mo_406928.main := by
  classical
  intro G _ _ n hn
  letI := Fintype.ofFinite G
  let d := Nat.log 2 (Nat.card G)
  have hc : Nat.card {H : Subgroup G | H.index = n} = (SubgroupCounting.fam n (⊥ : Subgroup G)).card := by
    simp [SubgroupCounting.fam, Nat.card_eq_fintype_card, Fintype.card_subtype]
  by_cases one : n = 1
  · subst n; simp [hc, SubgroupCounting.fam, Subgroup.index_eq_one]
  by_cases has : ∃ H : Subgroup G, H.index = n
  · obtain ⟨H,hi⟩ := has
    have hsize := H.index_mul_card.symm; rw [hi] at hsize
    have hp := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.card G)
    change Nat.card G < 2^(d+1) at hp
    have hd : Nat.card H ≤ 2^d * Nat.card (⊥ : Subgroup G) := by
      simp only [Subgroup.card_bot,mul_one]; rw [pow_succ,hsize] at hp
      have h2 : 2 ≤ n := by omega
      have := Nat.mul_le_mul_right (Nat.card H) h2
      omega
    have hb := SubgroupCounting.bound n (Nat.card H) (by omega) hsize d ⊥ hd
    rw [hc]; calc
      _ ≤ (((2*n)^d : ℕ) : ℝ) := by exact_mod_cast hb
      _ ≤ ((n:ℝ)^2)^d := by
        push_cast; gcongr
        have h2 : (2:ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
        nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (n:ℝ))]
      _ = (n:ℝ) ^ (2*(d:ℝ)) := by rw [Real.rpow_mul (by positivity)]; norm_num
      _ ≤ _ := by apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn); gcongr; simpa [d] using Real.natLog_le_logb (Nat.card G) 2
  · rw [hc]; have he : SubgroupCounting.fam n (⊥ : Subgroup G) = ∅ := by ext; simp [SubgroupCounting.fam]; exact fun hh => has ⟨_,hh⟩
    simp [he,Real.rpow_nonneg (by positivity : 0 ≤ (n:ℝ))]
