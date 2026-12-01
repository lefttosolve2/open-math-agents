import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R1_H2_R2_H1_R1
/- References:
The covering argument is given in the problem brief and the parent reduction (2026).
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos142.erdos_142.variants.lower.R12.H2.R1.H2.R2.H1.R1.lean
-/
open Finset
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
private lemma average (A B : Finset G) :
    ∃ t : G, ((B.filter fun x => x + t ∉ A).card : ℝ) ≤
      B.card * (1 - (A.card : ℝ) / Fintype.card G) := by
  classical
  let miss (t : G) := (B.filter fun x => x + t ∉ A).card
  have row (x : G) : (∑ t : G, if x + t ∉ A then 1 else 0 : ℕ) = (Aᶜ).card := by
    calc
      _ = ∑ t : G, if t ∉ A then 1 else 0 :=
        Equiv.sum_comp (Equiv.addLeft x) (fun t => if t ∉ A then 1 else 0)
      _ = _ := by rw [← Finset.card_filter]; congr 1; ext; simp
  have total : ∑ t, miss t = B.card * Aᶜ.card := by
    simp only [miss, Finset.card_filter]
    rw [Finset.sum_comm]
    simp only [row, sum_const, nsmul_eq_mul, Nat.cast_id]
  obtain ⟨t, _, ht⟩ := Finset.exists_min_image (univ : Finset G) miss univ_nonempty
  have H : Fintype.card G * miss t ≤ B.card * Aᶜ.card := by
    rw [← total]
    simpa using (Finset.sum_le_sum ht : (∑ _ : G, miss t) ≤ ∑ s, miss s)
  rw [Finset.card_compl] at H
  have ha := Finset.card_le_univ A
  have H' : (Fintype.card G : ℝ) * miss t ≤ B.card * ((Fintype.card G : ℝ) - A.card) := by
    exact_mod_cast H
  have hg : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  refine ⟨t, ?_⟩
  change (miss t : ℝ) ≤ _
  rw [← div_self hg.ne' , ← sub_div, ← mul_div_assoc, le_div_iff₀ hg]
  linarith

private lemma greedy (A : Finset G) (n : ℕ) :
    ∃ (t : Fin n → G) (B : Finset G),
      (∀ x, x ∉ B → ∃ i, x + t i ∈ A) ∧
      (B.card : ℝ) ≤ Fintype.card G * (1 - (A.card : ℝ) / Fintype.card G)^n := by
  classical
  induction n with
  | zero => exact ⟨Fin.elim0, univ, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨t, B, ht, hB⟩ := ih
    obtain ⟨s, hs⟩ := average A B
    refine ⟨Fin.cons s t, B.filter fun x => x + s ∉ A, ?_, ?_⟩
    · intro x hx
      by_cases h : x + s ∈ A
      · exact ⟨0, by simpa using h⟩
      · have h' : x ∉ B := fun hb => hx (mem_filter.mpr ⟨hb,h⟩)
        obtain ⟨i, hi⟩ := ht x h'
        exact ⟨i.succ, by simpa using hi⟩
    · rw [pow_succ, ← mul_assoc]
      apply hs.trans (mul_le_mul_of_nonneg_right hB _)
      have hg : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
      apply sub_nonneg.mpr
      apply (div_le_one hg).mpr
      exact_mod_cast Finset.card_le_univ A
private lemma largest (k : ℕ) : ∃ A : Finset G,
    (A : Set G).IsAPOfLengthFree k ∧ A.card = (univ : Finset G).maxAPFreeCard k ∧
    0 < A.card := by
  classical
  let F := (univ : Finset G).powerset.filter fun (t : Finset G) => (t : Set G).IsAPOfLengthFree k
  have mem : ({0} : Finset G) ∈ F := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (subset_univ _), ?_⟩
    intro S hS hp
    rw [← hp.card, ENat.card_coe_set_eq]
    simpa using Set.encard_mono hS
  obtain ⟨A, hA, he⟩ := exists_mem_eq_sup F ⟨_, mem⟩ Finset.card
  refine ⟨A, (mem_filter.mp hA).2, he.symm, ?_⟩
  have h := Finset.le_sup (f := Finset.card) mem
  simpa [he] using h

private lemma shiftFree {A : Finset G} {k : ℕ} (hA : (A : Set G).IsAPOfLengthFree k)
    {S : Set G} (s : G) (hs : ∀ x ∈ S, x + s ∈ A) : S.IsAPOfLengthFree k := by
  intro T hT hp
  let e := Equiv.addRight s
  apply hA (e '' T)
  · rintro _ ⟨x,hx,rfl⟩
    exact hs x (hT hx)
  · obtain ⟨a,d,hcard,heq⟩ := hp
    refine ⟨a+s,d,(ENat.card_congr (e.image T)).symm.trans hcard, ?_⟩
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [heq] at hx
      obtain ⟨n,hn,hx⟩ := hx
      exact ⟨n,hn,by change a+s+n • d = x+s; rw [← hx]; abel⟩
    · rintro ⟨n,hn,rfl⟩
      refine ⟨a+n • d, ?_, by change (a+n • d)+s = a+s+n • d; abel⟩
      rw [heq]
      exact ⟨n,hn,rfl⟩
private lemma growth (m : ℕ) (hm : 8 ≤ m) :
    (4 * (2:ℝ)^m + 1) < Real.exp ((m:ℝ)-1) := by
  induction m, hm using Nat.le_induction with
  | base =>
    norm_num
    have h := pow_lt_pow_left₀ (show (2.7:ℝ) < Real.exp 1 by linarith [Real.exp_one_gt_d9])
      (by norm_num : (0:ℝ) ≤ 2.7) (by decide : 7 ≠ 0)
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    linarith
  | succ m hm ih =>
    rw [Nat.cast_succ, show (m:ℝ)+1-1 = ((m:ℝ)-1)+1 by ring, Real.exp_add, pow_succ]
    have h := mul_lt_mul_of_pos_left (show (2:ℝ) < Real.exp 1 by linarith [Real.exp_one_gt_d9])
      (Real.exp_pos ((m:ℝ)-1))
    linarith

private lemma decay (m a : ℕ) (hm : 8 ≤ m) (ha : 0 < a)
    (hsize : a ≤ 4 * 2^m + 1) :
    let Q : ℕ := 4 * 2^m + 1
    (Q:ℝ) * (1 - (a:ℝ)/Q)^(Q*m/a) < 1 := by
  let Q : ℕ := 4 * 2^m + 1
  let n := Q*m/a
  change (Q:ℝ) * (1 - (a:ℝ)/Q)^n < 1
  have hQ : (0:ℝ) < Q := by dsimp [Q]; positivity
  have hle : (a:ℝ) ≤ Q := by exact_mod_cast hsize
  have hb : 0 ≤ 1 - (a:ℝ)/Q := sub_nonneg.mpr ((div_le_one hQ).mpr hle)
  have hr : (Q:ℝ)*m < a*((n:ℝ)+1) := by exact_mod_cast Nat.lt_mul_div_succ (Q*m) ha
  have hex : (n:ℝ)*(-((a:ℝ)/Q)) < 1-(m:ℝ) := by
    field_simp [hQ.ne']
    nlinarith
  have hg : (Q:ℝ) < Real.exp ((m:ℝ)-1) := by simpa [Q] using growth m hm
  calc
    _ ≤ (Q:ℝ) * Real.exp (-((a:ℝ)/Q))^n := by
      apply mul_le_mul_of_nonneg_left _ hQ.le
      apply pow_le_pow_left₀ hb
      linarith [Real.add_one_le_exp (-((a:ℝ)/Q))]
    _ ≤ Real.exp ((m:ℝ)-1) * Real.exp ((n:ℝ)*(-((a:ℝ)/Q))) := by
      rw [Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_right hg.le (by positivity)
    _ < Real.exp ((m:ℝ)-1) * Real.exp (1-(m:ℝ)) :=
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hex) (Real.exp_pos _)
    _ = 1 := by rw [← Real.exp_add]; simp
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R1_H2_R2_H1_R1.H1 := by
  classical
  intro k m _ hm
  let Q := 4 * 2^m + 1
  let G := ZMod Q
  have hg : Fintype.card G = Q := ZMod.card Q
  obtain ⟨A, hA, he, ha⟩ := largest (G := G) k
  have hsize : A.card ≤ Q := (Finset.card_le_univ A).trans_eq hg
  let n := Q * m / A.card
  obtain ⟨t, B, ht, hB⟩ := greedy A n
  rw [hg] at hB
  have hlt : (B.card : ℝ) < 1 := hB.trans_lt (decay m A.card hm ha hsize)
  have hzero : B.card < 1 := by exact_mod_cast hlt
  have hempty : B = ∅ := Finset.card_eq_zero.mp (by omega)
  have hit (x : G) : ∃ i, x + t i ∈ A := ht x (by simp [hempty])
  choose c hc using hit
  refine ⟨n, c, ?_, ?_⟩
  · intro i
    apply shiftFree hA (t i)
    intro x hx
    change c x = i at hx
    simpa [← hx] using hc x
  · rw [← he]
    exact Nat.mul_div_le (Q*m) A.card
