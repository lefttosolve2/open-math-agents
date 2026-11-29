import OMAStatements.S_oeis_a026085

namespace OEISA026085

open Polynomial

/-- The step polynomial `1 + X + X^2` for steps after index 3. -/
noncomputable def P : Polynomial ℤ := 1 + X + X ^ 2

/-- The step polynomial `1 + X^2` for the first 3 steps. -/
noncomputable def Q1 : Polynomial ℤ := 1 + X ^ 2

/-- The combined polynomial `(1 + X^2)^3` for the first 3 steps. -/
noncomputable def Q : Polynomial ℤ := Q1 ^ 3

/-- Generating polynomial for shifted endpoints of `n`-step admissible walks. -/
noncomputable def G : ℕ → Polynomial ℤ
  | 0 => 1
  | n + 1 => (if n + 1 ≤ 3 then Q1 else P) * G n

lemma G_add_three (m : ℕ) : G (m + 3) = Q * P ^ m := by
  induction m with
  | zero =>
    simp [G, Q]
    ring
  | succ m ih =>
    have hgt : ¬ (m + 4 ≤ 3) := by omega
    change (if m + 4 ≤ 3 then Q1 else P) * G (m + 3) = Q * P ^ (m + 1)
    rw [if_neg hgt, ih]
    ring

/-- Append a final integer height `t` to an `n`-step sequence. -/
def snoc {n : ℕ} (s : Fin (n + 1) → ℤ) (t : ℤ) : Fin (n + 2) → ℤ :=
  Fin.snoc (α := fun _ => ℤ) s t

lemma snoc_castSucc {n : ℕ} (s : Fin (n + 1) → ℤ) (t : ℤ) (i : Fin (n + 1)) :
    snoc s t i.castSucc = s i :=
  Fin.snoc_castSucc (α := fun _ => ℤ) t s i

lemma snoc_last {n : ℕ} (s : Fin (n + 1) → ℤ) (t : ℤ) :
    snoc s t (Fin.last (n + 1)) = t :=
  Fin.snoc_last (α := fun _ => ℤ) t s

/-- Admissible `n`-step walks ending at arbitrary integer height `t`. -/
def walksTo (n : ℕ) (t : ℤ) : Set (Fin (n + 1) → ℤ) :=
  {s | (∀ i : Fin (n + 1), i.val = 0 → s i = 0) ∧
       (∀ i : Fin (n + 1), i.val = n → s i = t) ∧
       (∀ i j : Fin (n + 1), j.val = i.val + 1 → j.val ≤ 3 → |s j - s i| = 1) ∧
       (∀ i j : Fin (n + 1), j.val = i.val + 1 → 3 < j.val → |s j - s i| ≤ 1)}

lemma walks_eq_walksTo (n : ℕ) : OMA.S_oeis_a026085.walks n = walksTo n 2 := rfl

lemma snoc_injective (n : ℕ) (t : ℤ) :
    Function.Injective (fun s : Fin (n + 1) → ℤ => snoc s t) := by
  intro s₁ s₂ h
  funext i
  have hi := congrFun h i.castSucc
  simpa [snoc_castSucc] using hi

lemma disjoint_snoc_image (n : ℕ) (t u v : ℤ) (huv : u ≠ v) :
    Disjoint ((fun s : Fin (n + 1) → ℤ => snoc s t) '' walksTo n u)
      ((fun s : Fin (n + 1) → ℤ => snoc s t) '' walksTo n v) := by
  rw [Set.disjoint_left]
  rintro _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, hEq⟩
  have hs : s₁ = s₂ := snoc_injective n t hEq.symm
  have h1 : s₁ (Fin.last n) = u := hs₁.2.1 (Fin.last n) rfl
  have h2 : s₂ (Fin.last n) = v := hs₂.2.1 (Fin.last n) rfl
  rw [hs] at h1
  exact huv (h1.symm.trans h2)

lemma snoc_mem_walksTo_succ {n : ℕ} {t u : ℤ} {s : Fin (n + 1) → ℤ}
    (hs : s ∈ walksTo n u)
    (h1 : n + 1 ≤ 3 → |t - u| = 1)
    (h2 : 3 < n + 1 → |t - u| ≤ 1) :
    snoc s t ∈ walksTo (n + 1) t := by
  rcases hs with ⟨h0, hlast, hle, hgt⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ ?_ i
    · intro hi
      simp [Fin.val_last] at hi
    · intro j hj
      rw [snoc_castSucc]
      exact h0 j hj
  · intro i hi
    have hEq : i = Fin.last (n + 1) := Fin.ext hi
    rw [hEq, snoc_last]
  · intro i j
    refine Fin.lastCases ?_ ?_ j
    · intro hji' hjle'
      have hiEq : i = (Fin.last n).castSucc := by
        apply Fin.ext
        simp only [Fin.val_castSucc, Fin.val_last]
        simp only [Fin.val_last] at hji'
        omega
      rw [hiEq, snoc_last, snoc_castSucc, hlast (Fin.last n) rfl]
      exact h1 (by simpa [Fin.val_last] using hjle')
    · intro j' hji' hjle'
      have hiLt : i.val < n + 1 := by
        simp only [Fin.val_castSucc] at hji'
        omega
      let i' : Fin (n + 1) := ⟨i.val, hiLt⟩
      have hiEq : i = i'.castSucc := Fin.ext rfl
      rw [hiEq, snoc_castSucc, snoc_castSucc]
      exact hle i' j' hji' hjle'
  · intro i j
    refine Fin.lastCases ?_ ?_ j
    · intro hji' hjgt'
      have hiEq : i = (Fin.last n).castSucc := by
        apply Fin.ext
        simp only [Fin.val_castSucc, Fin.val_last]
        simp only [Fin.val_last] at hji'
        omega
      rw [hiEq, snoc_last, snoc_castSucc, hlast (Fin.last n) rfl]
      exact h2 (by simpa [Fin.val_last] using hjgt')
    · intro j' hji' hjgt'
      have hiLt : i.val < n + 1 := by
        simp only [Fin.val_castSucc] at hji'
        omega
      let i' : Fin (n + 1) := ⟨i.val, hiLt⟩
      have hiEq : i = i'.castSucc := Fin.ext rfl
      rw [hiEq, snoc_castSucc, snoc_castSucc]
      exact hgt i' j' hji' hjgt'

lemma mem_walksTo_succ_decomp {n : ℕ} {t : ℤ} {s : Fin (n + 2) → ℤ}
    (hs : s ∈ walksTo (n + 1) t) :
    ∃ s' : Fin (n + 1) → ℤ,
      snoc s' t = s ∧
      s' ∈ walksTo n (s (Fin.last n).castSucc) ∧
      (n + 1 ≤ 3 → |t - s (Fin.last n).castSucc| = 1) ∧
      (3 < n + 1 → |t - s (Fin.last n).castSucc| ≤ 1) := by
  rcases hs with ⟨h0, hlast, hle, hgt⟩
  refine ⟨fun i => s i.castSucc, ?_, ?_, ?_, ?_⟩
  · funext i
    refine Fin.lastCases ?_ ?_ i
    · rw [snoc_last]
      exact (hlast (Fin.last (n + 1)) rfl).symm
    · intro j
      rw [snoc_castSucc]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      exact h0 i.castSucc hi
    · intro i hi
      have hEq : i = Fin.last n := Fin.ext hi
      rw [hEq]
    · intro i j hji hjle
      exact hle i.castSucc j.castSucc hji hjle
    · intro i j hji hjgt
      exact hgt i.castSucc j.castSucc hji hjgt
  · intro hn
    have hstep := hle (Fin.last n).castSucc (Fin.last (n + 1)) rfl hn
    rwa [hlast (Fin.last (n + 1)) rfl] at hstep
  · intro hn
    have hstep := hgt (Fin.last n).castSucc (Fin.last (n + 1)) rfl hn
    rwa [hlast (Fin.last (n + 1)) rfl] at hstep

lemma walksTo_succ_le (n : ℕ) (t : ℤ) (hn : n + 1 ≤ 3) :
    walksTo (n + 1) t =
      (fun s : Fin (n + 1) → ℤ => snoc s t) '' walksTo n (t + 1) ∪
      (fun s : Fin (n + 1) → ℤ => snoc s t) '' walksTo n (t - 1) := by
  ext s
  constructor
  · intro hs
    rcases mem_walksTo_succ_decomp hs with ⟨s', rfl, hs', h1, _⟩
    have habs : |t - snoc s' t (Fin.last n).castSucc| = 1 := h1 hn
    rw [snoc_castSucc] at habs hs'
    have hcases : s' (Fin.last n) = t + 1 ∨ s' (Fin.last n) = t - 1 := by
      rcases abs_cases (t - s' (Fin.last n)) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    rcases hcases with h | h
    · left
      exact ⟨s', h ▸ hs', rfl⟩
    · right
      exact ⟨s', h ▸ hs', rfl⟩
  · rintro (⟨s', hs', rfl⟩ | ⟨s', hs', rfl⟩)
    · exact snoc_mem_walksTo_succ hs' (fun _ => by norm_num) (fun h => by omega)
    · exact snoc_mem_walksTo_succ hs' (fun _ => by norm_num) (fun h => by omega)

lemma walksTo_succ_gt (n : ℕ) (t : ℤ) (hn : 3 < n + 1) :
    walksTo (n + 1) t =
      ((fun s : Fin (n + 1) → ℤ => snoc s t) '' walksTo n (t + 1) ∪
       (fun s : Fin (n + 1) → ℤ => snoc s t) '' walksTo n t) ∪
      (fun s : Fin (n + 1) → ℤ => snoc s t) '' walksTo n (t - 1) := by
  ext s
  constructor
  · intro hs
    rcases mem_walksTo_succ_decomp hs with ⟨s', rfl, hs', _, h2⟩
    have habs : |t - snoc s' t (Fin.last n).castSucc| ≤ 1 := h2 hn
    rw [snoc_castSucc] at habs hs'
    have hcases :
        s' (Fin.last n) = t + 1 ∨ s' (Fin.last n) = t ∨ s' (Fin.last n) = t - 1 := by
      rcases abs_cases (t - s' (Fin.last n)) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    rcases hcases with h | h | h
    · left; left; exact ⟨s', h ▸ hs', rfl⟩
    · left; right; exact ⟨s', h ▸ hs', rfl⟩
    · right; exact ⟨s', h ▸ hs', rfl⟩
  · rintro ((⟨s', hs', rfl⟩ | ⟨s', hs', rfl⟩) | ⟨s', hs', rfl⟩)
    · exact snoc_mem_walksTo_succ hs' (fun h => by omega) (fun _ => by norm_num)
    · exact snoc_mem_walksTo_succ hs' (fun h => by omega) (fun _ => by norm_num)
    · exact snoc_mem_walksTo_succ hs' (fun h => by omega) (fun _ => by norm_num)

lemma walksTo_zero_zero : walksTo 0 0 = {fun _ => 0} := by
  ext s
  constructor
  · intro hs
    funext i
    exact hs.1 i (Fin.eq_zero i ▸ rfl)
  · rintro rfl
    refine ⟨fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
    · intro i j hji _
      omega
    · intro i j hji _
      omega

lemma walksTo_zero_ne (t : ℤ) (ht : t ≠ 0) : walksTo 0 t = ∅ := by
  ext s
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hs
  have h1 : s 0 = 0 := hs.1 0 rfl
  have h2 : s 0 = t := hs.2.1 0 rfl
  exact ht (h2.symm.trans h1)

lemma walksTo_finite (n : ℕ) : ∀ t : ℤ, (walksTo n t).Finite := by
  induction n with
  | zero =>
    intro t
    by_cases ht : t = 0
    · rw [ht, walksTo_zero_zero]
      exact Set.finite_singleton _
    · rw [walksTo_zero_ne t ht]
      exact Set.finite_empty
  | succ n ih =>
    intro t
    by_cases hn : n + 1 ≤ 3
    · rw [walksTo_succ_le n t hn]
      exact ((ih (t + 1)).image _).union ((ih (t - 1)).image _)
    · rw [walksTo_succ_gt n t (by omega)]
      exact (((ih (t + 1)).image _).union ((ih t).image _)).union ((ih (t - 1)).image _)

lemma walksTo_eq_empty_of_lt (n : ℕ) : ∀ t : ℤ, t < -(n : ℤ) → walksTo n t = ∅ := by
  induction n with
  | zero =>
    intro t ht
    exact walksTo_zero_ne t (by omega)
  | succ n ih =>
    intro t ht
    by_cases hn : n + 1 ≤ 3
    · rw [walksTo_succ_le n t hn,
        ih (t + 1) (by omega), ih (t - 1) (by omega)]
      simp
    · rw [walksTo_succ_gt n t (by omega),
        ih (t + 1) (by omega), ih t (by omega), ih (t - 1) (by omega)]
      simp

lemma coeff_Q1_mul (f : Polynomial ℤ) (r : ℕ) :
    (Q1 * f).coeff r = f.coeff r + if 2 ≤ r then f.coeff (r - 2) else 0 := by
  rw [Q1, add_mul, one_mul, coeff_add]
  rcases r with _ | _ | r
  · simp [pow_two, mul_assoc]
  · simp [pow_two, mul_assoc]
  · simp [coeff_X_pow_mul]

lemma coeff_P_mul (f : Polynomial ℤ) (r : ℕ) :
    (P * f).coeff r =
      f.coeff r + (if 1 ≤ r then f.coeff (r - 1) else 0) +
      (if 2 ≤ r then f.coeff (r - 2) else 0) := by
  have hP : P * f = f + X * f + X ^ 2 * f := by
    rw [P]
    ring
  rw [hP, coeff_add, coeff_add]
  rcases r with _ | _ | r
  · simp [pow_two, mul_assoc]
  · simp [pow_two, mul_assoc]
  · simp [coeff_X_mul, coeff_X_pow_mul]

lemma walksTo_ncard (n : ℕ) :
    ∀ r : ℕ, ((walksTo n ((r : ℤ) - (n : ℤ))).ncard : ℤ) = (G n).coeff r := by
  induction n with
  | zero =>
    intro r
    cases r with
    | zero =>
      simp [walksTo_zero_zero, G]
    | succ r =>
      have hne : ((r + 1 : ℕ) : ℤ) - (0 : ℕ) ≠ 0 := by omega
      rw [walksTo_zero_ne _ hne]
      simp [G, coeff_one]
  | succ n ih =>
    intro r
    set t : ℤ := (r : ℤ) - ((n + 1 : ℕ) : ℤ)
    by_cases hn : n + 1 ≤ 3
    · have hG : G (n + 1) = Q1 * G n := by simp [G, hn]
      rw [hG, coeff_Q1_mul, walksTo_succ_le n t hn]
      have hdisj := disjoint_snoc_image n t (t + 1) (t - 1) (by omega)
      have hcard :
          ((fun s : Fin (n + 1) → ℤ => snoc s t) '' walksTo n (t + 1) ∪
           (fun s : Fin (n + 1) → ℤ => snoc s t) '' walksTo n (t - 1)).ncard =
          (walksTo n (t + 1)).ncard + (walksTo n (t - 1)).ncard := by
        rw [Set.ncard_union_eq hdisj ((walksTo_finite n (t + 1)).image _)
              ((walksTo_finite n (t - 1)).image _),
            Set.ncard_image_of_injective _ (snoc_injective n t),
            Set.ncard_image_of_injective _ (snoc_injective n t)]
      rw [hcard, Nat.cast_add]
      have ht1 : t + 1 = (r : ℤ) - (n : ℤ) := by dsimp [t]; ring
      rw [ht1, ih r]
      by_cases hr : 2 ≤ r
      · have htm : t - 1 = ((r - 2 : ℕ) : ℤ) - (n : ℤ) := by
          dsimp [t]; omega
        rw [if_pos hr, htm, ih (r - 2)]
      · have hlt : t - 1 < -(n : ℤ) := by dsimp [t]; omega
        rw [if_neg hr, walksTo_eq_empty_of_lt n (t - 1) hlt]
        simp
    · have hgt : 3 < n + 1 := by omega
      have hG : G (n + 1) = P * G n := by simp [G, hn]
      rw [hG, coeff_P_mul, walksTo_succ_gt n t hgt]
      have hdisj1 := disjoint_snoc_image n t (t + 1) t (by omega)
      have hdisj2 :
          Disjoint
            ((fun s : Fin (n + 1) → ℤ => snoc s t) '' walksTo n (t + 1) ∪
             (fun s : Fin (n + 1) → ℤ => snoc s t) '' walksTo n t)
            ((fun s : Fin (n + 1) → ℤ => snoc s t) '' walksTo n (t - 1)) :=
        Disjoint.union_left
          (disjoint_snoc_image n t (t + 1) (t - 1) (by omega))
          (disjoint_snoc_image n t t (t - 1) (by omega))
      have hcard :
          (((fun s : Fin (n + 1) → ℤ => snoc s t) '' walksTo n (t + 1) ∪
            (fun s : Fin (n + 1) → ℤ => snoc s t) '' walksTo n t) ∪
           (fun s : Fin (n + 1) → ℤ => snoc s t) '' walksTo n (t - 1)).ncard =
          (walksTo n (t + 1)).ncard + (walksTo n t).ncard + (walksTo n (t - 1)).ncard := by
        rw [Set.ncard_union_eq hdisj2
              (((walksTo_finite n (t + 1)).image _).union ((walksTo_finite n t).image _))
              ((walksTo_finite n (t - 1)).image _),
            Set.ncard_union_eq hdisj1 ((walksTo_finite n (t + 1)).image _)
              ((walksTo_finite n t).image _),
            Set.ncard_image_of_injective _ (snoc_injective n t),
            Set.ncard_image_of_injective _ (snoc_injective n t),
            Set.ncard_image_of_injective _ (snoc_injective n t)]
      rw [hcard, Nat.cast_add, Nat.cast_add]
      have ht1 : t + 1 = (r : ℤ) - (n : ℤ) := by dsimp [t]; ring
      rw [ht1, ih r]
      have hmid :
          ((walksTo n t).ncard : ℤ) = if 1 ≤ r then (G n).coeff (r - 1) else 0 := by
        by_cases hr1 : 1 ≤ r
        · have ht0 : t = ((r - 1 : ℕ) : ℤ) - (n : ℤ) := by dsimp [t]; omega
          rw [if_pos hr1, ht0, ih (r - 1)]
        · have hlt : t < -(n : ℤ) := by dsimp [t]; omega
          rw [if_neg hr1, walksTo_eq_empty_of_lt n t hlt]
          simp
      have hlow :
          ((walksTo n (t - 1)).ncard : ℤ) = if 2 ≤ r then (G n).coeff (r - 2) else 0 := by
        by_cases hr2 : 2 ≤ r
        · have htm : t - 1 = ((r - 2 : ℕ) : ℤ) - (n : ℤ) := by dsimp [t]; omega
          rw [if_pos hr2, htm, ih (r - 2)]
        · have hlt : t - 1 < -(n : ℤ) := by dsimp [t]; omega
          rw [if_neg hr2, walksTo_eq_empty_of_lt n (t - 1) hlt]
          simp
      rw [hmid, hlow]

lemma a_add_three_eq_coeff (m : ℕ) :
    OMA.S_oeis_a026085.a (m + 3) = (Q * P ^ m).coeff (m + 5) := by
  unfold OMA.S_oeis_a026085.a
  rw [walks_eq_walksTo]
  have h2 : (2 : ℤ) = ((m + 5 : ℕ) : ℤ) - ((m + 3 : ℕ) : ℤ) := by push_cast; ring
  rw [h2, walksTo_ncard (m + 3) (m + 5), G_add_three m]

/-- Palindromicity of a polynomial relative to degree `d`. -/
def IsPalindromic (d : ℕ) (f : Polynomial ℤ) : Prop :=
  (∀ r, d < r → f.coeff r = 0) ∧ (∀ r, r ≤ d → f.coeff (d - r) = f.coeff r)

lemma isPalindromic_one : IsPalindromic 0 1 := by
  refine ⟨?_, ?_⟩
  · intro r hr
    simp [coeff_one, Nat.ne_of_gt hr]
  · intro r hr
    have : r = 0 := by omega
    subst this
    rfl

lemma isPalindromic_Q1 : IsPalindromic 2 Q1 := by
  have hcoeff : ∀ r, Q1.coeff r = (if r = 0 then 1 else 0) + (if r = 2 then 1 else 0) := by
    intro r
    simp [Q1, coeff_one, coeff_X_pow]
  refine ⟨?_, ?_⟩
  · intro r hr
    rw [hcoeff]
    have h0 : r ≠ 0 := by omega
    have h2 : r ≠ 2 := by omega
    simp [h0, h2]
  · intro r hr
    rw [hcoeff, hcoeff]
    interval_cases r <;> rfl

lemma isPalindromic_P : IsPalindromic 2 P := by
  have hcoeff :
      ∀ r, P.coeff r =
        (if r = 0 then 1 else 0) + (if r = 1 then 1 else 0) + (if r = 2 then 1 else 0) := by
    intro r
    simp [P, coeff_one, coeff_X, coeff_X_pow, eq_comm]
  refine ⟨?_, ?_⟩
  · intro r hr
    rw [hcoeff]
    have h0 : r ≠ 0 := by omega
    have h1 : r ≠ 1 := by omega
    have h2 : r ≠ 2 := by omega
    simp [h0, h1, h2]
  · intro r hr
    rw [hcoeff, hcoeff]
    interval_cases r <;> rfl

lemma IsPalindromic.mul {d₁ d₂ : ℕ} {f g : Polynomial ℤ}
    (hf : IsPalindromic d₁ f) (hg : IsPalindromic d₂ g) :
    IsPalindromic (d₁ + d₂) (f * g) := by
  refine ⟨?_, ?_⟩
  · intro r hr
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h1 : d₁ < x.1
    · rw [hf.1 x.1 h1, zero_mul]
    · have h2 : d₂ < x.2 := by omega
      rw [hg.1 x.2 h2, mul_zero]
  · intro r hr
    have hfilt :
        ∀ m : ℕ, (f * g).coeff m =
          ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal m).filter (fun x => x.1 ≤ d₁ ∧ x.2 ≤ d₂),
            f.coeff x.1 * g.coeff x.2 := by
      intro m
      rw [coeff_mul, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : x.1 ≤ d₁ ∧ x.2 ≤ d₂
      · simp [h]
      · simp only [h, ↓reduceIte]
        by_cases h1 : d₁ < x.1
        · rw [hf.1 x.1 h1, zero_mul]
        · have h2 : d₂ < x.2 := by omega
          rw [hg.1 x.2 h2, mul_zero]
    rw [hfilt (d₁ + d₂ - r), hfilt r]
    refine Finset.sum_nbij' (fun x => (d₁ - x.1, d₂ - x.2)) (fun x => (d₁ - x.1, d₂ - x.2))
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
      omega
    · intro x hx
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
      omega
    · intro x hx
      simp only [Finset.mem_filter] at hx
      ext <;> dsimp <;> omega
    · intro x hx
      simp only [Finset.mem_filter] at hx
      ext <;> dsimp <;> omega
    · intro x hx
      simp only [Finset.mem_filter] at hx
      rw [hf.2 x.1 hx.2.1, hg.2 x.2 hx.2.2]

lemma IsPalindromic.pow {d : ℕ} {f : Polynomial ℤ} (hf : IsPalindromic d f) (m : ℕ) :
    IsPalindromic (m * d) (f ^ m) := by
  induction m with
  | zero =>
    simpa using isPalindromic_one
  | succ m ih =>
    have hdeg : (m + 1) * d = m * d + d := by ring
    rw [hdeg, pow_succ]
    exact ih.mul hf

lemma coeff_Q_mul_P_symm (k : ℕ) :
    (Q * P ^ (k + 1)).coeff (k + 2) = (Q * P ^ (k + 1)).coeff (k + 6) := by
  have hQ : IsPalindromic 6 Q := by
    simpa [Q] using isPalindromic_Q1.pow 3
  have hP : IsPalindromic (2 * k + 2) (P ^ (k + 1)) := by
    have h := isPalindromic_P.pow (k + 1)
    have hd : (k + 1) * 2 = 2 * k + 2 := by ring
    rwa [hd] at h
  have hQP : IsPalindromic (2 * k + 8) (Q * P ^ (k + 1)) := by
    have h := hQ.mul hP
    have hd : 6 + (2 * k + 2) = 2 * k + 8 := by ring
    rwa [hd] at h
  have hsym := hQP.2 (k + 6) (by omega)
  have hsub : 2 * k + 8 - (k + 6) = k + 2 := by omega
  rwa [hsub] at hsym

lemma coeff_X_mul_derivative_sub (H : Polynomial ℤ) (M : ℕ) :
    (X * derivative H - C (M : ℤ) * H).coeff M = 0 := by
  cases M with
  | zero =>
    simp
  | succ m =>
    rw [coeff_sub, coeff_X_mul, coeff_derivative, coeff_C_mul]
    push_cast
    ring

lemma derivative_cert (k : ℕ) :
    derivative ((X ^ 8 - 1) * Q * P ^ (k + 1)) =
      (8 * X ^ 7 * Q1 + (X ^ 8 - 1) * (6 * X)) * Q1 ^ 2 * P ^ (k + 1) +
      (X ^ 8 - 1) * Q1 ^ 3 * (C ((k + 1 : ℕ) : ℤ) * P ^ k * (1 + 2 * X)) := by
  have hdP : derivative P = 1 + 2 * X := by
    simp [P, derivative_add, derivative_pow]
  have hdQ1 : derivative Q1 = 2 * X := by
    simp [Q1, derivative_add, derivative_pow]
  have hdQ : derivative Q = 6 * X * Q1 ^ 2 := by
    rw [Q, derivative_pow, hdQ1]
    simp only [Nat.cast_ofNat, map_ofNat]
    ring
  have hdX8 : derivative (X ^ 8 - 1 : Polynomial ℤ) = 8 * X ^ 7 := by
    simp [derivative_sub, derivative_pow]
  have hdPk : derivative (P ^ (k + 1)) = C ((k + 1 : ℕ) : ℤ) * P ^ k * (1 + 2 * X) := by
    rw [derivative_pow, hdP]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one]
  rw [derivative_mul, derivative_mul, hdX8, hdQ, hdPk, Q]
  ring

lemma poly_identity (k : ℕ) :
    C ((k : ℤ) + 10) * (Q * P ^ (k + 5)) +
    C (-5 * (k : ℤ) - 41) * (X * (Q * P ^ (k + 4))) +
    C (4 * ((k : ℤ) + 4)) * (X ^ 2 * (Q * P ^ (k + 3))) +
    C (8 * ((k : ℤ) + 7)) * (X ^ 3 * (Q * P ^ (k + 2))) +
    C (-5 * (k : ℤ) - 6) * (X ^ 4 * (Q * P ^ (k + 1))) +
    C (3 * (-(k : ℤ) - 1)) * (X ^ 5 * (Q * P ^ k)) =
    (X * derivative ((X ^ 8 - 1) * Q * P ^ (k + 1)) -
      C ((k + 10 : ℕ) : ℤ) * ((X ^ 8 - 1) * Q * P ^ (k + 1))) -
    C (4 : ℤ) * (X ^ 4 * (Q * P ^ (k + 1)) - X ^ 8 * (Q * P ^ (k + 1))) := by
  rw [derivative_cert k]
  have hp5 : P ^ (k + 5) = P ^ 5 * P ^ k := by rw [pow_add]; ring
  have hp4 : P ^ (k + 4) = P ^ 4 * P ^ k := by rw [pow_add]; ring
  have hp3 : P ^ (k + 3) = P ^ 3 * P ^ k := by rw [pow_add]; ring
  have hp2 : P ^ (k + 2) = P ^ 2 * P ^ k := by rw [pow_add]; ring
  have hp1 : P ^ (k + 1) = P * P ^ k := by rw [pow_succ]; ring
  rw [hp5, hp4, hp3, hp2, hp1, Q]
  have hc1 : C ((k + 1 : ℕ) : ℤ) = C (k : ℤ) + 1 := by push_cast; simp
  have hc10 : C ((k + 10 : ℕ) : ℤ) = C (k : ℤ) + 10 := by push_cast; simp
  rw [hc1, hc10]
  simp only [map_add, map_sub, map_mul, map_neg, map_ofNat, map_one]
  suffices hcore :
      (C (k : ℤ) + 10) * (Q1 * P ^ 5) +
      (-5 * C (k : ℤ) - 41) * (X * (Q1 * P ^ 4)) +
      (4 * (C (k : ℤ) + 4)) * (X ^ 2 * (Q1 * P ^ 3)) +
      (8 * (C (k : ℤ) + 7)) * (X ^ 3 * (Q1 * P ^ 2)) +
      (-5 * C (k : ℤ) - 6) * (X ^ 4 * (Q1 * P)) +
      (3 * (-C (k : ℤ) - 1)) * (X ^ 5 * Q1) =
      (X * ((8 * X ^ 7 * Q1 + (X ^ 8 - 1) * (6 * X)) * P +
        (X ^ 8 - 1) * Q1 * ((C (k : ℤ) + 1) * (1 + 2 * X))) -
        (C (k : ℤ) + 10) * ((X ^ 8 - 1) * Q1 * P)) -
      4 * (X ^ 4 * (Q1 * P) - X ^ 8 * (Q1 * P)) by
    calc
      _ = ((C (k : ℤ) + 10) * (Q1 * P ^ 5) +
          (-5 * C (k : ℤ) - 41) * (X * (Q1 * P ^ 4)) +
          (4 * (C (k : ℤ) + 4)) * (X ^ 2 * (Q1 * P ^ 3)) +
          (8 * (C (k : ℤ) + 7)) * (X ^ 3 * (Q1 * P ^ 2)) +
          (-5 * C (k : ℤ) - 6) * (X ^ 4 * (Q1 * P)) +
          (3 * (-C (k : ℤ) - 1)) * (X ^ 5 * Q1)) * (Q1 ^ 2 * P ^ k) := by ring
      _ = ((X * ((8 * X ^ 7 * Q1 + (X ^ 8 - 1) * (6 * X)) * P +
            (X ^ 8 - 1) * Q1 * ((C (k : ℤ) + 1) * (1 + 2 * X))) -
            (C (k : ℤ) + 10) * ((X ^ 8 - 1) * Q1 * P)) -
          4 * (X ^ 4 * (Q1 * P) - X ^ 8 * (Q1 * P))) * (Q1 ^ 2 * P ^ k) := by rw [hcore]
      _ = _ := by ring
  rw [Q1, P]
  ring

lemma recurrence_shifted (k : ℕ) :
    ((k : ℤ) + 10) * OMA.S_oeis_a026085.a (k + 8) +
    (-5 * (k : ℤ) - 41) * OMA.S_oeis_a026085.a (k + 7) +
    4 * ((k : ℤ) + 4) * OMA.S_oeis_a026085.a (k + 6) +
    8 * ((k : ℤ) + 7) * OMA.S_oeis_a026085.a (k + 5) +
    (-5 * (k : ℤ) - 6) * OMA.S_oeis_a026085.a (k + 4) +
    3 * (-(k : ℤ) - 1) * OMA.S_oeis_a026085.a (k + 3) = 0 := by
  have h := congrArg (fun f : Polynomial ℤ => f.coeff (k + 10)) (poly_identity k)
  simp only [coeff_add, coeff_sub, coeff_C_mul] at h
  have h1 : (X * (Q * P ^ (k + 4))).coeff (k + 10) = (Q * P ^ (k + 4)).coeff (k + 9) := by
    have : k + 10 = (k + 9) + 1 := by omega
    rw [this, coeff_X_mul]
  have h2 : (X ^ 2 * (Q * P ^ (k + 3))).coeff (k + 10) = (Q * P ^ (k + 3)).coeff (k + 8) := by
    have : k + 10 = (k + 8) + 2 := by omega
    rw [this, coeff_X_pow_mul]
  have h3 : (X ^ 3 * (Q * P ^ (k + 2))).coeff (k + 10) = (Q * P ^ (k + 2)).coeff (k + 7) := by
    have : k + 10 = (k + 7) + 3 := by omega
    rw [this, coeff_X_pow_mul]
  have h4 : (X ^ 4 * (Q * P ^ (k + 1))).coeff (k + 10) = (Q * P ^ (k + 1)).coeff (k + 6) := by
    have : k + 10 = (k + 6) + 4 := by omega
    rw [this, coeff_X_pow_mul]
  have h5 : (X ^ 5 * (Q * P ^ k)).coeff (k + 10) = (Q * P ^ k).coeff (k + 5) := by
    have : k + 10 = (k + 5) + 5 := by omega
    rw [this, coeff_X_pow_mul]
  have h8 : (X ^ 8 * (Q * P ^ (k + 1))).coeff (k + 10) = (Q * P ^ (k + 1)).coeff (k + 2) := by
    have : k + 10 = (k + 2) + 8 := by omega
    rw [this, coeff_X_pow_mul]
  have hderiv :
      (X * derivative ((X ^ 8 - 1) * Q * P ^ (k + 1))).coeff (k + 10) -
        ((k + 10 : ℕ) : ℤ) * ((X ^ 8 - 1) * Q * P ^ (k + 1)).coeff (k + 10) = 0 := by
    have hd := coeff_X_mul_derivative_sub ((X ^ 8 - 1) * Q * P ^ (k + 1)) (k + 10)
    rwa [coeff_sub, coeff_C_mul] at hd
  rw [h1, h2, h3, h4, h5, h8, hderiv, coeff_Q_mul_P_symm k] at h
  simp only [sub_self, mul_zero] at h
  have ha0 : (Q * P ^ (k + 5)).coeff (k + 10) = OMA.S_oeis_a026085.a (k + 8) := by
    simpa [Nat.add_assoc] using (a_add_three_eq_coeff (k + 5)).symm
  have ha1 : (Q * P ^ (k + 4)).coeff (k + 9) = OMA.S_oeis_a026085.a (k + 7) := by
    simpa [Nat.add_assoc] using (a_add_three_eq_coeff (k + 4)).symm
  have ha2 : (Q * P ^ (k + 3)).coeff (k + 8) = OMA.S_oeis_a026085.a (k + 6) := by
    simpa [Nat.add_assoc] using (a_add_three_eq_coeff (k + 3)).symm
  have ha3 : (Q * P ^ (k + 2)).coeff (k + 7) = OMA.S_oeis_a026085.a (k + 5) := by
    simpa [Nat.add_assoc] using (a_add_three_eq_coeff (k + 2)).symm
  have ha4 : (Q * P ^ (k + 1)).coeff (k + 6) = OMA.S_oeis_a026085.a (k + 4) := by
    simpa [Nat.add_assoc] using (a_add_three_eq_coeff (k + 1)).symm
  have ha5 : (Q * P ^ k).coeff (k + 5) = OMA.S_oeis_a026085.a (k + 3) := by
    exact (a_add_three_eq_coeff k).symm
  rw [ha0, ha1, ha2, ha3, ha4, ha5] at h
  exact h

lemma recurrence : ∀ n : ℕ, 9 ≤ n →
    ((n : ℤ) + 2) * OMA.S_oeis_a026085.a n +
    (-5 * (n : ℤ) - 1) * OMA.S_oeis_a026085.a (n - 1) +
    4 * ((n : ℤ) - 4) * OMA.S_oeis_a026085.a (n - 2) +
    8 * ((n : ℤ) - 1) * OMA.S_oeis_a026085.a (n - 3) +
    (-5 * (n : ℤ) + 34) * OMA.S_oeis_a026085.a (n - 4) +
    3 * (-(n : ℤ) + 7) * OMA.S_oeis_a026085.a (n - 5) = 0 := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
  have h1 : k + 8 - 1 = k + 7 := by omega
  have h2 : k + 8 - 2 = k + 6 := by omega
  have h3 : k + 8 - 3 = k + 5 := by omega
  have h4 : k + 8 - 4 = k + 4 := by omega
  have h5 : k + 8 - 5 = k + 3 := by omega
  rw [h1, h2, h3, h4, h5]
  have h := recurrence_shifted k
  push_cast
  linarith

end OEISA026085

theorem OMA.solution : type_of% @OMA.S_oeis_a026085.main :=
  OEISA026085.recurrence
