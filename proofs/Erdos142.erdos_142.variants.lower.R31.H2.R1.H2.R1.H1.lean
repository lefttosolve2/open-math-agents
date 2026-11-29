import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H2_R1_H2_R1
import Mathlib.Tactic

/-! Dyadic density from own interval subadditivity. Parent: bennybuoy, PR87497.
The AP and interval helper proofs are reused from my accepted basicinterval source. -/

theorem m1_no_pos_ap {S : Finset ℕ} {k : ℕ} (hk : 1 < k)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
  rintro ⟨a, d, hd, ha⟩
  let f : ℕ → ℕ := fun i => a + i * d
  let U := (Finset.range k).image f
  have hinj : Function.Injective f := by
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  have hcard : ENat.card (U : Set ℕ) = (k : ℕ∞) := by
    simp [U, Finset.card_image_of_injective _ hinj]
  have hsub : (U : Set ℕ) ⊆ (S : Set ℕ) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact ha i (Finset.mem_range.mp hi)
  have hterms : (U : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      refine ⟨i, ?_, ?_⟩
      · exact_mod_cast Finset.mem_range.mp hi
      · simp [f]
    · rintro ⟨i, hi, rfl⟩
      apply Finset.mem_image.mpr
      refine ⟨i, Finset.mem_range.mpr ?_, ?_⟩
      · exact_mod_cast hi
      · simp [f]
  have hle := hf (U : Set ℕ) hsub ⟨a, d, hcard, hterms⟩
  have : k ≤ 1 := by exact_mod_cast hle
  omega

theorem m1_free_of_no_pos_ap {S : Finset ℕ} {k : ℕ}
    (hf : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) :
    (S : Set ℕ).IsAPOfLengthFree k := by
  intro T hT hprog
  obtain ⟨a, d, hcardT, hterms⟩ := hprog
  by_cases hd : d = 0
  · have hsub : T ⊆ {a} := by
      intro x hx
      rw [hterms] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      simp [hd]
    have hs : T.Subsingleton := Set.subsingleton_of_subset_singleton hsub
    have hle : ENat.card T ≤ 1 :=
      (ENat.card_le_one_iff_subsingleton T).mpr ((Set.subsingleton_coe T).mpr hs)
    simpa only [hcardT] using hle
  · exfalso
    apply hf
    refine ⟨a, d, Nat.pos_of_ne_zero hd, ?_⟩
    intro i hi
    apply hT
    rw [hterms]
    refine ⟨i, ?_, ?_⟩
    · exact_mod_cast hi
    · simp
theorem m1_interval_card_le (k N : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 N) (hf : (S : Set ℕ).IsAPOfLengthFree k) :
    S.card ≤ Erdos142.r k N := by
  classical
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S,hS,hf,rfl⟩
  refine ⟨N,?_⟩
  rintro c ⟨T,hT,_,rfl⟩
  simpa using Finset.card_le_card hT

theorem m1_r_add_le (k M N : ℕ) :
    Erdos142.r k (M+N) ≤ Erdos142.r k M + Erdos142.r k N := by
  classical
  by_cases hk0 : k=0
  · subst k
    simp [Erdos142.r,Set.IsAPOfLengthFree.maxCard_zero]
  by_cases hk1 : k=1
  · subst k
    simp [Erdos142.r,Set.IsAPOfLengthFree.maxCard_one]
  have hk : 1<k := by omega
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  apply csSup_le'
  rintro c ⟨S,hS,hf,rfl⟩
  have hfree := m1_no_pos_ap hk hf
  let L := S.filter (fun x => x ≤ M)
  let R := S.filter (fun x => ¬ x ≤ M)
  let T := R.image (fun x => x-M)
  have hL : L ⊆ Finset.Icc 1 M := by
    intro x hx
    have h := Finset.mem_filter.mp hx
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hS h.1)).1,h.2⟩
  have hLf : ¬ ∃ a d : ℕ, 0<d ∧ ∀ i<k, a+i*d ∈ L := by
    rintro ⟨a,d,hd,ha⟩
    exact hfree ⟨a,d,hd,fun i hi => (Finset.mem_filter.mp (ha i hi)).1⟩
  have hLc := m1_interval_card_le k M L hL (m1_free_of_no_pos_ap hLf)
  have hT : T ⊆ Finset.Icc 1 N := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    have h := Finset.mem_filter.mp hy
    have hyN := (Finset.mem_Icc.mp (hS h.1)).2
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hTf : ¬ ∃ a d : ℕ, 0<d ∧ ∀ i<k, a+i*d ∈ T := by
    rintro ⟨a,d,hd,ha⟩
    apply hfree
    refine ⟨M+a,d,hd,?_⟩
    intro i hi
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp (ha i hi)
    have h := Finset.mem_filter.mp hy
    have heq : M+a+i*d=y := by omega
    rw [heq]
    exact h.1
  have hTc := m1_interval_card_le k N T hT (m1_free_of_no_pos_ap hTf)
  have hRc : T.card=R.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    change x-M=y-M at he
    omega
  have hsum : L.card+R.card=S.card :=
    Finset.card_filter_add_card_filter_not (fun x => x≤M)
  rw [← hsum,← hRc]
  exact Nat.add_le_add hLc hTc


theorem m1_dyadic_density_antitone (k : ℕ) :
    Antitone (fun i : ℕ => (Erdos142.r k (2 ^ i) : ℝ) / (2 : ℝ) ^ i) := by
  apply antitone_nat_of_succ_le
  intro i
  have hn : Erdos142.r k (2 ^ (i + 1)) ≤ 2 * Erdos142.r k (2 ^ i) := by
    simpa only [pow_succ, Nat.mul_two, two_mul] using
      m1_r_add_le k (2 ^ i) (2 ^ i)
  have hr : (Erdos142.r k (2 ^ (i + 1)) : ℝ) ≤
      2 * (Erdos142.r k (2 ^ i) : ℝ) := by exact_mod_cast hn
  calc
    (Erdos142.r k (2 ^ (i + 1)) : ℝ) / (2 : ℝ) ^ (i + 1) ≤
        (2 * (Erdos142.r k (2 ^ i) : ℝ)) / (2 : ℝ) ^ (i + 1) :=
      div_le_div_of_nonneg_right hr (by positivity)
    _ = (Erdos142.r k (2 ^ i) : ℝ) / (2 : ℝ) ^ i := by
      rw [pow_succ]
      field_simp

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R1_H2_R1.H1 := by
  intro k hk
  exact m1_dyadic_density_antitone k
