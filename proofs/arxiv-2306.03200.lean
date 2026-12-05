import OMAStatements.S_arxiv_2306_03200
import Mathlib

namespace OMA.P_arxiv_2306_03200

open OMA.S_arxiv_2306_03200

lemma m_ee (w v : ℤ) (hw : w % 2 = 0) (hv : v % 2 = 0) : (w * (v + w)) % 4 = 0 % 4 := by
  obtain ⟨a, rfl⟩ : ∃ a, w = 2 * a := ⟨w / 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, v = 2 * b := ⟨v / 2, by omega⟩
  have h : 2 * a * (2 * b + 2 * a) = 4 * (a * (b + a)) := by ring
  rw [h]; omega

lemma m_eo (w v : ℤ) (hw : w % 2 = 0) (hv : v % 2 = 1) : (w * (v + w)) % 4 = w % 4 := by
  obtain ⟨a, rfl⟩ : ∃ a, w = 2 * a := ⟨w / 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, v = 2 * b + 1 := ⟨v / 2, by omega⟩
  have h : 2 * a * (2 * b + 1 + 2 * a) = 2 * a + 4 * (a * (b + a)) := by ring
  rw [h]; omega

lemma m_oe (w v : ℤ) (hw : w % 2 = 1) (hv : v % 2 = 0) : (w * (v + w)) % 4 = (v + 1) % 4 := by
  obtain ⟨a, rfl⟩ : ∃ a, w = 2 * a + 1 := ⟨w / 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, v = 2 * b := ⟨v / 2, by omega⟩
  have h : (2 * a + 1) * (2 * b + (2 * a + 1)) = 2 * b + 1 + 4 * (a * a + a * b + a) := by ring
  rw [h]; omega

lemma m_oo (w v : ℤ) (hw : w % 2 = 1) (hv : v % 2 = 1) : (w * (v + w)) % 4 = (v + w) % 4 := by
  obtain ⟨a, rfl⟩ : ∃ a, w = 2 * a + 1 := ⟨w / 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, v = 2 * b + 1 := ⟨v / 2, by omega⟩
  have h : (2 * a + 1) * (2 * b + 1 + (2 * a + 1)) =
      2 * b + 1 + (2 * a + 1) + 4 * (a * a + a * b + a) := by ring
  rw [h]; omega

lemma dvd_sum_of_mod (m a : Fin 8 → ℤ) (h : ∀ i, m i % 4 = a i % 4) (ha : 4 ∣ ∑ i, a i) :
    4 ∣ ∑ i, m i := by
  rw [Fin.sum_univ_eight] at ha ⊢
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  omega

lemma cross_dvd (w v : Fin 8 → ℤ) (hw : InE8 w) (hv : InE8 v) :
    4 ∣ ∑ i, w i * (v i + w i) := by
  obtain ⟨hwp, hws⟩ := hw
  obtain ⟨hvp, hvs⟩ := hv
  rcases hwp with hwe | hwo <;> rcases hvp with hve | hvo
  · exact dvd_sum_of_mod _ (fun _ => 0)
      (fun i => m_ee _ _ (Int.even_iff.mp (hwe i)) (Int.even_iff.mp (hve i))) (by simp)
  · exact dvd_sum_of_mod _ w
      (fun i => m_eo _ _ (Int.even_iff.mp (hwe i)) (Int.odd_iff.mp (hvo i))) hws
  · exact dvd_sum_of_mod _ (fun i => v i + 1)
      (fun i => m_oe _ _ (Int.odd_iff.mp (hwo i)) (Int.even_iff.mp (hve i)))
      (by rw [Fin.sum_univ_eight] at hvs ⊢; omega)
  · exact dvd_sum_of_mod _ (fun i => v i + w i)
      (fun i => m_oo _ _ (Int.odd_iff.mp (hwo i)) (Int.odd_iff.mp (hvo i)))
      (by rw [Fin.sum_univ_eight] at hvs hws ⊢; omega)

lemma norm_inv (u v : Fin 8 → ℤ) (hv : InE8 v) (h : In2E8 (u - v)) :
    e8norm u % 4 = e8norm v % 4 := by
  obtain ⟨w, hw, hz⟩ := h
  have key : ∀ i, u i ^ 2 = v i ^ 2 + 4 * (w i * (v i + w i)) := by
    intro i
    have h1 : u i - v i = 2 * w i := hz i
    have h2 : u i = v i + 2 * w i := by omega
    rw [h2]; ring
  have hsum : ∑ i, u i ^ 2 = ∑ i, v i ^ 2 + 4 * ∑ i, w i * (v i + w i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => key i)
  obtain ⟨k, hk⟩ := cross_dvd w v hw hv
  unfold e8norm
  rw [hsum, hk]
  omega

lemma sum_update (f : Fin 8 → ℤ) (p : Fin 8) (a : ℤ) :
    ∑ i, Function.update f p a i = (∑ i, f i) - f p + a := by
  have h : ∀ i, Function.update f p a i = f i + (if i = p then a - f p else 0) := by
    intro i
    by_cases hi : i = p
    · subst hi; simp
    · simp [hi]
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp
  ring

lemma sum_sq_update (f : Fin 8 → ℤ) (p : Fin 8) (a : ℤ) :
    ∑ i, Function.update f p a i ^ 2 = (∑ i, f i ^ 2) - f p ^ 2 + a ^ 2 := by
  have h : ∀ i, Function.update f p a i ^ 2 = Function.update (fun j => f j ^ 2) p (a ^ 2) i := by
    intro i
    by_cases hi : i = p
    · subst hi; simp
    · simp [hi]
  rw [Finset.sum_congr rfl (fun i _ => h i), sum_update]

lemma forall_update (P : ℤ → Prop) (f : Fin 8 → ℤ) (p : Fin 8) (a : ℤ) (ha : P a)
    (hf : ∀ i, P (f i)) : ∀ i, P (Function.update f p a i) := by
  intro i
  by_cases hi : i = p
  · rw [hi, Function.update_self]; exact ha
  · rw [Function.update_of_ne hi]; exact hf i

lemma rel_update (v f g : Fin 8 → ℤ) (p : Fin 8) (a b : ℤ) (hab : a - v p = 2 * b)
    (hfg : ∀ i, f i - v i = 2 * g i) :
    ∀ i, Function.update f p a i - v i = 2 * Function.update g p b i := by
  intro i
  by_cases hi : i = p
  · rw [hi, Function.update_self, Function.update_self]; exact hab
  · rw [Function.update_of_ne hi, Function.update_of_ne hi]; exact hfg i

lemma forall_fin8 (P : Fin 8 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) : ∀ i, P i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

lemma sum_parity (w : Fin 8 → ℤ) (h : (∀ i, Even (w i)) ∨ (∀ i, Odd (w i))) :
    (∑ i, w i) % 2 = 0 := by
  rw [Fin.sum_univ_eight]
  rcases h with h | h
  · have h' := fun i => Int.even_iff.mp (h i)
    have h0 := h' 0; have h1 := h' 1; have h2 := h' 2; have h3 := h' 3
    have h4 := h' 4; have h5 := h' 5; have h6 := h' 6; have h7 := h' 7
    omega
  · have h' := fun i => Int.odd_iff.mp (h i)
    have h0 := h' 0; have h1 := h' 1; have h2 := h' 2; have h3 := h' 3
    have h4 := h' 4; have h5 := h' 5; have h6 := h' 6; have h7 := h' 7
    omega

lemma sq_b1 (b : ℤ) (h0 : 0 ≤ b) (h1 : b ≤ 1) : (2 * b) ^ 2 = 4 * b := by
  have h : b = 0 ∨ b = 1 := by omega
  rcases h with rfl | rfl <;> norm_num

lemma sq_b2 (b : ℤ) (h0 : 0 ≤ b) (h1 : b ≤ 1) : (2 * b - 2) ^ 2 = 4 - 4 * b := by
  have h : b = 0 ∨ b = 1 := by omega
  rcases h with rfl | rfl <;> norm_num

lemma sq_b3 (b : ℤ) (h0 : 0 ≤ b) (h1 : b ≤ 1) : (1 - 2 * b) ^ 2 = 1 := by
  have h : b = 0 ∨ b = 1 := by omega
  rcases h with rfl | rfl <;> norm_num

lemma mk_in2 (z w : Fin 8 → ℤ) (hw : (∀ i, w i % 2 = 0) ∨ (∀ i, w i % 2 = 1))
    (hsw : 4 ∣ ∑ i, w i) (h : ∀ i, z i = 2 * w i) : In2E8 z :=
  ⟨w, ⟨hw.imp (fun h i => Int.even_iff.mpr (h i)) (fun h i => Int.odd_iff.mpr (h i)), hsw⟩, h⟩

lemma mk_goal (v u w : Fin 8 → ℤ) (hu : (∀ i, u i % 2 = 0) ∨ (∀ i, u i % 2 = 1))
    (hsu : 4 ∣ ∑ i, u i) (hw : (∀ i, w i % 2 = 0) ∨ (∀ i, w i % 2 = 1))
    (hsw : 4 ∣ ∑ i, w i) (h : ∀ i, u i - v i = 2 * w i)
    (hn : ∑ i, u i ^ 2 = 8 ∨ ∑ i, u i ^ 2 = 16) :
    ∃ u, InE8 u ∧ In2E8 (u - v) ∧ (∑ i, u i ^ 2 = 8 ∨ ∑ i, u i ^ 2 = 16) :=
  ⟨u, ⟨hu.imp (fun h i => Int.even_iff.mpr (h i)) (fun h i => Int.odd_iff.mpr (h i)), hsu⟩,
    mk_in2 (u - v) w hw hsw h, hn⟩

-- generic fix in the all-even case: flip the sign of one coordinate that is 2 mod 4
lemma even_fix (v u0 w0 : Fin 8 → ℤ) (hu0 : ∀ i, u0 i % 2 = 0) (hsu : 4 ∣ ∑ i, u0 i)
    (hw0 : (∀ i, Even (w0 i)) ∨ (∀ i, Odd (w0 i)))
    (h : ∀ i, u0 i - v i = 2 * w0 i)
    (hp : ¬ (4 ∣ ∑ i, w0 i) → ∃ p, u0 p % 4 = 2)
    (hn : ∑ i, u0 i ^ 2 = 8 ∨ ∑ i, u0 i ^ 2 = 16) :
    ∃ u, InE8 u ∧ In2E8 (u - v) ∧ (∑ i, u i ^ 2 = 8 ∨ ∑ i, u i ^ 2 = 16) := by
  by_cases hd : 4 ∣ ∑ i, w0 i
  · exact ⟨u0, ⟨Or.inl fun i => Int.even_iff.mpr (hu0 i), hsu⟩, ⟨w0, ⟨hw0, hd⟩, h⟩, hn⟩
  · obtain ⟨p, hp2⟩ := hp hd
    have hpar := sum_parity w0 hw0
    have hup := hu0 p
    refine ⟨Function.update u0 p (-u0 p), ⟨Or.inl ?_, ?_⟩,
      ⟨Function.update w0 p (w0 p - u0 p), ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact forall_update (fun x => Even x) u0 p _ (Int.even_iff.mpr (by omega))
        (fun i => Int.even_iff.mpr (hu0 i))
    · rw [sum_update]; omega
    · rcases hw0 with he | ho
      · left
        have := Int.even_iff.mp (he p)
        exact forall_update (fun x => Even x) w0 p _ (Int.even_iff.mpr (by omega)) he
      · right
        have := Int.odd_iff.mp (ho p)
        exact forall_update (fun x => Odd x) w0 p _ (Int.odd_iff.mpr (by omega)) ho
    · rw [sum_update]; omega
    · exact rel_update v u0 w0 p _ _ (by have := h p; omega) h
    · rw [sum_sq_update]
      have : (-u0 p) ^ 2 = u0 p ^ 2 := by ring
      rw [this]
      rcases hn with hn | hn
      · left; omega
      · right; omega

-- all coordinates congruent to the same 2c (c = 0 or 1) mod 4: the class of 4 e_0
lemma even_const (v t : Fin 8 → ℤ) (c : ℤ) (hc : c = 0 ∨ c = 1)
    (hv : ∀ i, v i = 2 * c + 4 * t i) (hn : ¬ In2E8 v) :
    ∃ u, InE8 u ∧ In2E8 (u - v) ∧ (∑ i, u i ^ 2 = 8 ∨ ∑ i, u i ^ 2 = 16) := by
  obtain ⟨T, hT⟩ : ∃ T, T = t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7 := ⟨_, rfl⟩
  obtain ⟨q, hq | hq⟩ : ∃ q, T = 2 * q ∨ T = 2 * q + 1 := ⟨T / 2, by omega⟩
  · exfalso
    apply hn
    refine mk_in2 v (fun i => c + 2 * t i) ?_ ⟨2 * c + q, ?_⟩ (fun i => by have := hv i; omega)
    · rcases hc with rfl | rfl
      · left; intro i; omega
      · right; intro i; omega
    · rw [Fin.sum_univ_eight]; omega
  · refine mk_goal v (Function.update (fun _ => 0) 0 4)
      (Function.update (fun i => -c - 2 * t i) 0 (2 - c - 2 * t 0)) (Or.inl ?_) ?_ ?_
      ⟨-2 * c - q, ?_⟩ ?_ ?_
    · exact forall_update (fun x => x % 2 = 0) _ 0 _ (by norm_num) (fun i => by norm_num)
    · rw [sum_update]; simp
    · rcases hc with rfl | rfl
      · left
        exact forall_update (fun x => x % 2 = 0) _ 0 _ (by omega) (fun i => by omega)
      · right
        exact forall_update (fun x => x % 2 = 1) _ 0 _ (by omega) (fun i => by omega)
    · rw [sum_update]; simp only [Fin.sum_univ_eight]; omega
    · exact rel_update v _ _ 0 _ _ (by have := hv 0; omega) (fun i => by have := hv i; omega)
    · rw [sum_sq_update]; simp

lemma even_case (v b t : Fin 8 → ℤ) (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1)
    (hv : ∀ i, v i = 2 * b i + 4 * t i) (hsum : 4 ∣ ∑ i, v i) (hn : ¬ In2E8 v) :
    ∃ u, InE8 u ∧ In2E8 (u - v) ∧ (∑ i, u i ^ 2 = 8 ∨ ∑ i, u i ^ 2 = 16) := by
  obtain ⟨k, hk⟩ := hsum
  rw [Fin.sum_univ_eight] at hk
  have v0 := hv 0; have v1 := hv 1; have v2 := hv 2; have v3 := hv 3
  have v4 := hv 4; have v5 := hv 5; have v6 := hv 6; have v7 := hv 7
  have l0 := hb0 0; have l1 := hb0 1; have l2 := hb0 2; have l3 := hb0 3
  have l4 := hb0 4; have l5 := hb0 5; have l6 := hb0 6; have l7 := hb0 7
  have u0 := hb1 0; have u1 := hb1 1; have u2 := hb1 2; have u3 := hb1 3
  have u4 := hb1 4; have u5 := hb1 5; have u6 := hb1 6; have u7 := hb1 7
  obtain ⟨B, hB⟩ : ∃ B, B = b 0 + b 1 + b 2 + b 3 + b 4 + b 5 + b 6 + b 7 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7 := ⟨_, rfl⟩
  have hBc : B = 0 ∨ B = 2 ∨ B = 4 ∨ B = 6 ∨ B = 8 := by omega
  have hlow : (B = 2 ∨ B = 4) →
      ∃ u, InE8 u ∧ In2E8 (u - v) ∧ (∑ i, u i ^ 2 = 8 ∨ ∑ i, u i ^ 2 = 16) := by
    intro hB24
    refine even_fix v (fun i => 2 * b i) (fun i => -2 * t i) (fun i => by omega)
      ⟨k - T, by rw [Fin.sum_univ_eight]; omega⟩ (Or.inl fun i => Int.even_iff.mpr (by omega))
      (fun i => by have := hv i; omega) ?_ ?_
    · intro _
      by_contra hne
      push Not at hne
      have hz : ∀ i, b i = 0 := fun i => by
        have := hne i; have := hb0 i; have := hb1 i; omega
      have z0 := hz 0; have z1 := hz 1; have z2 := hz 2; have z3 := hz 3
      have z4 := hz 4; have z5 := hz 5; have z6 := hz 6; have z7 := hz 7
      omega
    · have hsq : ∀ i, (2 * b i) ^ 2 = 4 * b i := fun i => sq_b1 _ (hb0 i) (hb1 i)
      simp only [Fin.sum_univ_eight, hsq]
      omega
  rcases hBc with hB0 | hB2 | hB4 | hB6 | hB8
  · have hz : ∀ i, b i = 0 := by apply forall_fin8 <;> omega
    exact even_const v t 0 (Or.inl rfl) (fun i => by have := hv i; have := hz i; omega) hn
  · exact hlow (Or.inl hB2)
  · exact hlow (Or.inr hB4)
  · refine even_fix v (fun i => 2 * b i - 2) (fun i => -1 - 2 * t i) (fun i => by omega)
      ⟨-1, by rw [Fin.sum_univ_eight]; omega⟩ (Or.inr fun i => Int.odd_iff.mpr (by omega))
      (fun i => by have := hv i; omega) ?_ ?_
    · intro _
      by_contra hne
      push Not at hne
      have hz : ∀ i, b i = 1 := fun i => by
        have := hne i; have := hb0 i; have := hb1 i; omega
      have z0 := hz 0; have z1 := hz 1; have z2 := hz 2; have z3 := hz 3
      have z4 := hz 4; have z5 := hz 5; have z6 := hz 6; have z7 := hz 7
      omega
    · have hsq : ∀ i, (2 * b i - 2) ^ 2 = 4 - 4 * b i := fun i => sq_b2 _ (hb0 i) (hb1 i)
      simp only [Fin.sum_univ_eight, hsq]
      omega
  · have hz : ∀ i, b i = 1 := by apply forall_fin8 <;> omega
    exact even_const v t 1 (Or.inr rfl) (fun i => by have := hv i; have := hz i; omega) hn

lemma odd_case (v b t : Fin 8 → ℤ) (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1)
    (hv : ∀ i, v i = 1 - 2 * b i + 4 * t i) (hsum : 4 ∣ ∑ i, v i) :
    ∃ u, InE8 u ∧ In2E8 (u - v) ∧ (∑ i, u i ^ 2 = 8 ∨ ∑ i, u i ^ 2 = 16) := by
  obtain ⟨k, hk⟩ := hsum
  rw [Fin.sum_univ_eight] at hk
  have v0 := hv 0; have v1 := hv 1; have v2 := hv 2; have v3 := hv 3
  have v4 := hv 4; have v5 := hv 5; have v6 := hv 6; have v7 := hv 7
  have hsq : ∀ i, (1 - 2 * b i) ^ 2 = 1 := fun i => sq_b3 _ (hb0 i) (hb1 i)
  obtain ⟨T, hT⟩ : ∃ T, T = t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7 := ⟨_, rfl⟩
  obtain ⟨q, hq | hq⟩ : ∃ q, T = 2 * q ∨ T = 2 * q + 1 := ⟨T / 2, by omega⟩
  · refine mk_goal v (fun i => 1 - 2 * b i) (fun i => -2 * t i) (Or.inr fun i => by omega)
      ⟨k - T, ?_⟩ (Or.inl fun i => by omega) ⟨-q, ?_⟩ (fun i => by have := hv i; omega) ?_
    · rw [Fin.sum_univ_eight]; omega
    · rw [Fin.sum_univ_eight]; omega
    · left
      simp only [Fin.sum_univ_eight, hsq]
      norm_num
  · refine mk_goal v (Function.update (fun i => 1 - 2 * b i) 0 (-3 * (1 - 2 * b 0)))
      (Function.update (fun i => -2 * t i) 0 (-2 * t 0 - 2 * (1 - 2 * b 0))) (Or.inr ?_)
      ⟨k - T - (1 - 2 * b 0), ?_⟩ (Or.inl ?_) ⟨-q - 1 + b 0, ?_⟩ ?_ ?_
    · exact forall_update (fun x => x % 2 = 1) _ 0 _ (by omega) (fun i => by omega)
    · rw [sum_update]; simp only [Fin.sum_univ_eight]; omega
    · exact forall_update (fun x => x % 2 = 0) _ 0 _ (by omega) (fun i => by omega)
    · rw [sum_update]; simp only [Fin.sum_univ_eight]; omega
    · exact rel_update v _ _ 0 _ _ (by omega) (fun i => by have := hv i; omega)
    · right
      rw [sum_sq_update]
      have h9 : (-3 * (1 - 2 * b 0)) ^ 2 = 9 := by rw [mul_pow, hsq 0]; norm_num
      simp only [Fin.sum_univ_eight, hsq, h9]
      norm_num

lemma exists_rep (v : Fin 8 → ℤ) (hv : InE8 v) (hn : ¬ In2E8 v) :
    ∃ u, InE8 u ∧ In2E8 (u - v) ∧ (∑ i, u i ^ 2 = 8 ∨ ∑ i, u i ^ 2 = 16) := by
  obtain ⟨hpar, hsum⟩ := hv
  rcases hpar with he | ho
  · exact even_case v (fun i => v i % 4 / 2) (fun i => v i / 4) (fun i => by omega)
      (fun i => by omega) (fun i => by have := Int.even_iff.mp (he i); omega) hsum hn
  · exact odd_case v (fun i => v i % 4 / 2) (fun i => (v i + 1) / 4) (fun i => by omega)
      (fun i => by omega) (fun i => by have := Int.odd_iff.mp (ho i); omega) hsum

end OMA.P_arxiv_2306_03200

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_03200.main := by
  intro v hv hn
  obtain ⟨u, hu, huv, h | h⟩ := OMA.P_arxiv_2306_03200.exists_rep v hv hn
  · left
    have hu2 : OMA.S_arxiv_2306_03200.e8norm u = 2 := by
      unfold OMA.S_arxiv_2306_03200.e8norm; rw [h]; norm_num
    refine ⟨⟨u, hu, huv, hu2⟩, fun u' _ hu'v => ?_⟩
    have h1 := OMA.P_arxiv_2306_03200.norm_inv u' v hv hu'v
    have h2 := OMA.P_arxiv_2306_03200.norm_inv u v hv huv
    omega
  · right
    have hu4 : OMA.S_arxiv_2306_03200.e8norm u = 4 := by
      unfold OMA.S_arxiv_2306_03200.e8norm; rw [h]; norm_num
    refine ⟨⟨u, hu, huv, hu4⟩, fun u' _ hu'v => ?_⟩
    have h1 := OMA.P_arxiv_2306_03200.norm_inv u' v hv hu'v
    have h2 := OMA.P_arxiv_2306_03200.norm_inv u v hv huv
    omega
