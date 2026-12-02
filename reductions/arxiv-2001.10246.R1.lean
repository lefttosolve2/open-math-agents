import OMAStatements.S_arxiv_2001_10246

-- Reduction arxiv-2001.10246.R1 of Criteria for apwenian sequences
-- Credit: @Corcholog
-- Proves the conjecture for all non-primitive substitutions ((!c) not in sigma c),
-- establishes exact H1/H2/H3 Hankel-determinant obstructions for both {-1,1} and {0,1}
-- apwenian sequences, and decouples the remaining primitive cases into H1 (ApwenianPM)
-- and H2 (Apwenian01).

namespace OMA.R_arxiv_2001_10246_R1

private lemma flatMap_length_ge (σ : Bool → List Bool) (hne : ∀ x, σ x ≠ []) :
    ∀ l : List Bool, l.length ≤ (l.flatMap σ).length
  | [] => by simp
  | x :: xs => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have hx : 1 ≤ (σ x).length := List.length_pos_of_ne_nil (hne x)
    have hxs := flatMap_length_ge σ hne xs
    omega

private lemma iter_head (σ : Bool → List Bool) (c : Bool)
    (hhead : (σ c).head? = some c) :
    ∀ k : ℕ, (OMA.S_arxiv_2001_10246.iter σ c k).head? = some c
  | 0 => rfl
  | k + 1 => by
    have ih := iter_head σ c hhead k
    cases h : OMA.S_arxiv_2001_10246.iter σ c k with
    | nil => simp [h] at ih
    | cons x xs =>
      simp only [h, List.head?_cons, Option.some.injEq] at ih
      subst ih
      simp only [OMA.S_arxiv_2001_10246.iter, h, List.flatMap_cons]
      cases hs : σ x with
      | nil => simp [hs] at hhead
      | cons y ys =>
        simp only [hs, List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        rfl

private lemma iter_length_ge (σ : Bool → List Bool) (c : Bool)
    (hne : ∀ x, σ x ≠ []) (hhead : (σ c).head? = some c) (hlen : 2 ≤ (σ c).length) :
    ∀ k : ℕ, k + 1 ≤ (OMA.S_arxiv_2001_10246.iter σ c k).length
  | 0 => by simp [OMA.S_arxiv_2001_10246.iter]
  | k + 1 => by
    have ih := iter_length_ge σ c hne hhead hlen k
    have hh := iter_head σ c hhead k
    cases h : OMA.S_arxiv_2001_10246.iter σ c k with
    | nil => simp [h] at hh
    | cons x xs =>
      simp only [h, List.head?_cons, Option.some.injEq] at hh
      subst hh
      simp only [h, List.length_cons] at ih
      simp only [OMA.S_arxiv_2001_10246.iter, h, List.flatMap_cons, List.length_append]
      have hxs := flatMap_length_ge σ hne xs
      omega

private lemma u_zero (σ : Bool → List Bool) (c : Bool) (u : ℕ → Bool)
    (hu : ∀ k n (h : n < (OMA.S_arxiv_2001_10246.iter σ c k).length),
      u n = (OMA.S_arxiv_2001_10246.iter σ c k)[n]) :
    u 0 = c := by
  have h0 := hu 0 0 (by simp [OMA.S_arxiv_2001_10246.iter])
  simpa [OMA.S_arxiv_2001_10246.iter] using h0

private lemma nonprim_iter_all (σ : Bool → List Bool) (c : Bool)
    (hnp : (!c) ∉ σ c) :
    ∀ k : ℕ, ∀ x ∈ OMA.S_arxiv_2001_10246.iter σ c k, x = c
  | 0, x, hx => by simpa [OMA.S_arxiv_2001_10246.iter] using hx
  | k + 1, x, hx => by
    simp only [OMA.S_arxiv_2001_10246.iter, List.mem_flatMap] at hx
    rcases hx with ⟨y, hy, hxy⟩
    have hyc : y = c := nonprim_iter_all σ c hnp k y hy
    subst hyc
    by_contra hxc
    have hnot : x = !y := by cases x <;> cases y <;> simp_all
    exact hnp (hnot ▸ hxy)

private lemma nonprim_u_const (σ : Bool → List Bool) (c : Bool) (u : ℕ → Bool)
    (hne : ∀ x, σ x ≠ []) (hhead : (σ c).head? = some c) (hlen : 2 ≤ (σ c).length)
    (hu : ∀ k n (h : n < (OMA.S_arxiv_2001_10246.iter σ c k).length),
      u n = (OMA.S_arxiv_2001_10246.iter σ c k)[n])
    (hnp : (!c) ∉ σ c) (n : ℕ) : u n = c := by
  have hlt : n < (OMA.S_arxiv_2001_10246.iter σ c n).length := by
    have := iter_length_ge σ c hne hhead hlen n
    omega
  rw [hu n n hlt]
  exact nonprim_iter_all σ c hnp n _ (List.getElem_mem hlt)

private lemma hankel_1 (a : ℕ → ℤ) : OMA.S_arxiv_2001_10246.hankel a 1 = a 0 := by
  simp [OMA.S_arxiv_2001_10246.hankel, Matrix.det_fin_one]

private lemma hankel_2 (a : ℕ → ℤ) :
    OMA.S_arxiv_2001_10246.hankel a 2 = a 0 * a 2 - a 1 * a 1 := by
  simp [OMA.S_arxiv_2001_10246.hankel, Matrix.det_fin_two]

private lemma hankel_3 (a : ℕ → ℤ) :
    OMA.S_arxiv_2001_10246.hankel a 3 =
      a 0 * a 2 * a 4 - a 0 * a 3 * a 3 - a 1 * a 1 * a 4 +
      2 * a 1 * a 2 * a 3 - a 2 * a 2 * a 2 := by
  simp only [OMA.S_arxiv_2001_10246.hankel, Matrix.det_fin_three, Matrix.of_apply]
  change a (0 + 0) * a (1 + 1) * a (2 + 2) - a (0 + 0) * a (1 + 2) * a (2 + 1) -
    a (0 + 1) * a (1 + 0) * a (2 + 2) + a (0 + 1) * a (1 + 2) * a (2 + 0) +
    a (0 + 2) * a (1 + 0) * a (2 + 1) - a (0 + 2) * a (1 + 1) * a (2 + 0) = _
  ring

private lemma not_apwenianPM_of_eq02 (u : ℕ → Bool) (h02 : u 0 = u 2) :
    ¬ OMA.S_arxiv_2001_10246.ApwenianPM (fun n => if u n then 1 else -1) := by
  intro hap
  have h2 := (hap 2 (by omega)).2
  rw [hankel_2] at h2
  have hval : (if u 0 then (1 : ℤ) else -1) * (if u 2 then 1 else -1) -
      (if u 1 then 1 else -1) * (if u 1 then 1 else -1) = 0 := by
    rw [h02]
    cases u 2 <;> cases u 1 <;> norm_num
  rw [hval] at h2
  rcases h2 with ⟨k, hk⟩
  omega

private lemma not_apwenianPM_of_h3 (u : ℕ → Bool) (h02 : u 0 ≠ u 2)
    (h3 : (if u 4 then (1 : ℤ) else -1) ≠
      (if u 0 then 1 else -1) * (if u 1 then 1 else -1) * (if u 3 then 1 else -1)) :
    ¬ OMA.S_arxiv_2001_10246.ApwenianPM (fun n => if u n then 1 else -1) := by
  intro hap
  have hodd := (hap 3 (by omega)).2
  rw [hankel_3] at hodd
  have hzero : OMA.S_arxiv_2001_10246.hankel (fun n => if u n then 1 else -1) 3 = 0 := by
    rw [hankel_3]
    cases hu0 : u 0 <;> cases hu1 : u 1 <;> cases hu2 : u 2 <;>
      cases hu3 : u 3 <;> cases hu4 : u 4 <;>
      simp [hu0, hu1, hu2, hu3, hu4] at h02 h3 ⊢
  rw [hankel_3] at hzero
  rw [hzero] at hodd
  rcases hodd with ⟨k, hk⟩
  omega

private lemma not_apwenian01_of_zero_false (u : ℕ → Bool) (h0 : u 0 = false) :
    ¬ OMA.S_arxiv_2001_10246.Apwenian01 (fun n => if u n then 1 else 0) := by
  intro hap
  have h1 := hap 1 (by omega)
  rw [hankel_1, h0] at h1
  rcases h1 with ⟨k, hk⟩
  simp at hk
  omega

private lemma not_apwenian01_of_eq12 (u : ℕ → Bool) (h0 : u 0 = true) (h12 : u 1 = u 2) :
    ¬ OMA.S_arxiv_2001_10246.Apwenian01 (fun n => if u n then 1 else 0) := by
  intro hap
  have h2 := hap 2 (by omega)
  rw [hankel_2, h0, h12] at h2
  have hval : (if true then (1 : ℤ) else 0) * (if u 2 then 1 else 0) -
      (if u 2 then 1 else 0) * (if u 2 then 1 else 0) = 0 := by
    cases u 2 <;> norm_num
  rw [hval] at h2
  rcases h2 with ⟨k, hk⟩
  omega

private lemma not_apwenian01_of_h3 (u : ℕ → Bool) (h0 : u 0 = true) (h12 : u 1 ≠ u 2)
    (h3 : u 1 ≠ (u 3 != u 4)) :
    ¬ OMA.S_arxiv_2001_10246.Apwenian01 (fun n => if u n then 1 else 0) := by
  intro hap
  have hodd := hap 3 (by omega)
  rw [hankel_3] at hodd
  rcases hodd with ⟨k, hk⟩
  cases hu1 : u 1 <;> cases hu2 : u 2 <;> cases hu3 : u 3 <;> cases hu4 : u 4 <;>
    simp [h0, hu1, hu2, hu3, hu4] at h12 h3 hk <;> omega

def H1 : Prop :=
  ∀ (σ : Bool → List Bool) (c : Bool) (u : ℕ → Bool),
    (∀ x, σ x ≠ []) →
    (∃ x y, (σ x).length ≠ (σ y).length) →
    (σ c).head? = some c →
    2 ≤ (σ c).length →
    (∀ k n (h : n < (OMA.S_arxiv_2001_10246.iter σ c k).length),
      u n = (OMA.S_arxiv_2001_10246.iter σ c k)[n]) →
    (!c) ∈ σ c →
    u 0 ≠ u 2 →
    (if u 4 then (1 : ℤ) else -1) =
      (if u 0 then 1 else -1) * (if u 1 then 1 else -1) * (if u 3 then 1 else -1) →
    ¬ OMA.S_arxiv_2001_10246.ApwenianPM (fun n => if u n then 1 else -1)

def H2 : Prop :=
  ∀ (σ : Bool → List Bool) (u : ℕ → Bool),
    (∀ x, σ x ≠ []) →
    (∃ x y, (σ x).length ≠ (σ y).length) →
    (σ true).head? = some true →
    2 ≤ (σ true).length →
    (∀ k n (h : n < (OMA.S_arxiv_2001_10246.iter σ true k).length),
      u n = (OMA.S_arxiv_2001_10246.iter σ true k)[n]) →
    false ∈ σ true →
    u 1 ≠ u 2 →
    u 1 = (u 3 != u 4) →
    ¬ OMA.S_arxiv_2001_10246.Apwenian01 (fun n => if u n then 1 else 0)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2001_10246.main := by
  intro h1 h2 σ c u hne hnonconst hhead hlen hu
  have hu0 : u 0 = c := u_zero σ c u hu
  by_cases hprim : (!c) ∈ σ c
  · constructor
    · by_cases h02 : u 0 = u 2
      · exact not_apwenianPM_of_eq02 u h02
      · by_cases hpm3 : (if u 4 then (1 : ℤ) else -1) =
            (if u 0 then 1 else -1) * (if u 1 then 1 else -1) * (if u 3 then 1 else -1)
        · exact h1 σ c u hne hnonconst hhead hlen hu hprim h02 hpm3
        · exact not_apwenianPM_of_h3 u h02 hpm3
    · cases hc : c
      · exact not_apwenian01_of_zero_false u (hu0.trans hc)
      · subst hc
        by_cases h12 : u 1 = u 2
        · exact not_apwenian01_of_eq12 u hu0 h12
        · by_cases h013 : u 1 = (u 3 != u 4)
          · exact h2 σ u hne hnonconst hhead hlen hu hprim h12 h013
          · exact not_apwenian01_of_h3 u hu0 h12 h013
  · have hconst : ∀ n, u n = c := nonprim_u_const σ c u hne hhead hlen hu hprim
    constructor
    · exact not_apwenianPM_of_eq02 u (by rw [hconst 0, hconst 2])
    · cases hc : c
      · exact not_apwenian01_of_zero_false u (by rw [hconst 0, hc])
      · exact not_apwenian01_of_eq12 u (by rw [hconst 0, hc]) (by rw [hconst 1, hconst 2])

end OMA.R_arxiv_2001_10246_R1
