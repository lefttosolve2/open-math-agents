import OMAStatements.S_oeis_a026135

-- Proof of Mathar's recurrence for OEIS A026135.
-- Credit: @richardhazinski-create
-- Route: first-step decomposition of nonnegative {-1,0,1}-walks gives a height recursion;
-- the cumulative trinomial counts P satisfy the same recursion, so the number of walks of
-- length m from height h is P(m,h+1) - P(m,-h-1) (reflection, proved by induction).
-- Hence a(m+1) = 2T0+3T1+2T2+T3 (trinomial coefficients), and the recurrence follows from
-- the contiguous relation (k+1+m)T(m,k+1) = (m-k+1)T(m,k-1) - k T(m,k).

namespace OMA.A026135Proof
open OMA.S_oeis_a026135


/-- trinomial-type counts: T m d = number of {-1,0,1}-walks of length m with displacement d. -/
def T : ℕ → ℤ → ℤ
  | 0, d => if d = 0 then 1 else 0
  | m + 1, d => T m (d - 1) + T m d + T m (d + 1)

theorem T_neg : ∀ m (d : ℤ), T m (-d) = T m d
  | 0, d => by simp [T]
  | m + 1, d => by
    simp only [T]
    rw [show -d - 1 = -(d + 1) by ring, show -d + 1 = -(d - 1) by ring,
      T_neg m (d + 1), T_neg m d, T_neg m (d - 1)]
    ring

theorem T_rel : ∀ m (k : ℤ), (k + 1 + m) * T m (k + 1) = (m - k + 1) * T m (k - 1) - k * T m k
  | 0, k => by
    simp only [T]
    rcases lt_trichotomy k 0 with h | h | h
    · rcases eq_or_lt_of_le (show k ≤ -1 by omega) with h1 | h1
      · subst h1; norm_num
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
    · subst h; norm_num
    · rcases eq_or_lt_of_le (show 1 ≤ k by omega) with h1 | h1
      · subst h1; norm_num
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
  | m + 1, k => by
    have h1 := T_rel m (k - 1)
    have h2 := T_rel m k
    have h3 := T_rel m (k + 1)
    simp only [T]
    push_cast
    rw [show k - 1 + 1 = k by ring] at h1
    rw [show k + 1 + 1 = k + 2 by ring, show k + 1 - 1 = k by ring] at h3
    rw [show k - 1 - 1 = k - 2 by ring] at h1
    rw [show k + 1 - 1 = k by ring, show k + 1 + 1 = k + 2 by ring, show k - 1 - 1 = k - 2 by ring,
      show k - 1 + 1 = k by ring]
    linear_combination h1 + h3 + h2

/-- the closed form: A m = a (m+1). -/
def A (m : ℕ) : ℤ := 2 * T m 0 + 3 * T m 1 + 2 * T m 2 + T m 3

theorem A_rec (M : ℕ) :
    ((M + 4 : ℕ) + 2 : ℤ) * A (M + 3) + 3 * (-((M + 4 : ℕ) : ℤ) - 1) * A (M + 2)
      + (-((M + 4 : ℕ) : ℤ) - 2) * A (M + 1) + 3 * (((M + 4 : ℕ) : ℤ) - 3) * A M = 0 := by
  have R1 := T_rel M 1
  have R2 := T_rel M 2
  have R3 := T_rel M 3
  have R4 := T_rel M 4
  have R5 := T_rel M 5
  have s1 := T_neg M 1
  have s2 := T_neg M 2
  have s3 := T_neg M 3
  simp only [A, T]
  norm_num at R1 R2 R3 R4 R5 s1 s2 s3 ⊢
  linear_combination (1 : ℤ) * (2 * R1 + 4 * R2 + 3 * R3 + 2 * R4 + R5) + 21 * s1 + (3 * (M:ℤ) + 24) * s2 + (2 * (M:ℤ) + 12) * s3



def F (m h : ℕ) : Set (Fin (m + 1) → ℕ) :=
  {s | s 0 = h ∧ ∀ i : Fin m, |(s i.succ : ℤ) - (s i.castSucc : ℤ)| ≤ 1}

theorem F_zero (h : ℕ) : F 0 h = {fun _ => h} := by
  ext s
  simp only [F, Set.mem_singleton_iff, IsEmpty.forall_iff, and_true]
  constructor
  · intro hs; funext i; rw [show i = 0 from Subsingleton.elim (α := Fin 1) i 0, hs]
  · rintro rfl; rfl

theorem F_succ (m h : ℕ) :
    F (m + 1) h = Fin.cons h '' ((if 1 ≤ h then F m (h - 1) else ∅) ∪ F m h ∪ F m (h + 1)) := by
  ext s
  constructor
  · rintro ⟨h0, hst⟩
    refine ⟨Fin.tail s, ?_, ?_⟩
    · have h1 := hst 0
      simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, h0] at h1
      have htail : ∀ i : Fin m, |((Fin.tail s) i.succ : ℤ) - ((Fin.tail s) i.castSucc : ℤ)| ≤ 1 := by
        intro i
        have := hst i.succ
        simpa [Fin.tail] using this
      have ht0 : Fin.tail s 0 = s 1 := rfl
      rcases abs_le.mp h1 with ⟨l, u⟩
      have : s 1 = h - 1 ∧ 1 ≤ h ∨ s 1 = h ∨ s 1 = h + 1 := by omega
      rcases this with ⟨e, hh⟩ | e | e
      · left; left; rw [if_pos hh]; exact ⟨by rw [ht0, e], htail⟩
      · left; right; exact ⟨by rw [ht0, e], htail⟩
      · right; exact ⟨by rw [ht0, e], htail⟩
    · rw [← h0]; exact Fin.cons_self_tail s
  · rintro ⟨t, ht, rfl⟩
    have key : ∀ t : Fin (m + 1) → ℕ, (t 0 = h - 1 ∧ 1 ≤ h ∨ t 0 = h ∨ t 0 = h + 1) →
        (∀ i : Fin m, |(t i.succ : ℤ) - (t i.castSucc : ℤ)| ≤ 1) → Fin.cons h t ∈ F (m + 1) h := by
      intro t h0 hst
      refine ⟨by simp, ?_⟩
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_one]
        rw [abs_le]; constructor <;> omega
      · simpa [Fin.cons_succ, ← Fin.succ_castSucc] using hst j
    rcases ht with (ht | ht) | ht
    · by_cases hh : 1 ≤ h
      · rw [if_pos hh] at ht; exact key t (Or.inl ⟨ht.1, hh⟩) ht.2
      · rw [if_neg hh] at ht; exact ht.elim
    · exact key t (Or.inr (Or.inl ht.1)) ht.2
    · exact key t (Or.inr (Or.inr ht.1)) ht.2

theorem F_finite : ∀ m h, (F m h).Finite
  | 0, h => by rw [F_zero]; exact Set.finite_singleton _
  | m + 1, h => by
    rw [F_succ]
    refine Set.Finite.image _ ?_
    refine ((Set.Finite.union ?_ (F_finite m h)).union (F_finite m (h + 1)))
    split_ifs
    · exact F_finite m (h - 1)
    · exact Set.finite_empty

theorem F_disj (m a b : ℕ) (hab : a ≠ b) : Disjoint (F m a) (F m b) := by
  rw [Set.disjoint_left]
  rintro s ⟨ha, -⟩ ⟨hb, -⟩
  exact hab (ha.symm.trans hb)

theorem F_ncard_succ (m h : ℕ) :
    ((F (m + 1) h).ncard : ℤ) = (if 1 ≤ h then ((F m (h - 1)).ncard : ℤ) else 0)
      + (F m h).ncard + (F m (h + 1)).ncard := by
  rw [F_succ, Set.ncard_image_of_injective]
  swap
  · intro x y hxy
    exact Fin.cons_right_injective (α := fun _ => ℕ) h hxy
  have f0 : (if 1 ≤ h then F m (h - 1) else ∅).Finite := by
    split_ifs
    · exact F_finite m _
    · exact Set.finite_empty
  have d0 : Disjoint (if 1 ≤ h then F m (h - 1) else ∅) (F m h) := by
    split_ifs with hh
    · exact F_disj m _ _ (by omega)
    · exact Set.empty_disjoint _
  have d1 : Disjoint ((if 1 ≤ h then F m (h - 1) else ∅) ∪ F m h) (F m (h + 1)) := by
    rw [Set.disjoint_union_left]
    refine ⟨?_, F_disj m _ _ (by omega)⟩
    split_ifs with hh
    · exact F_disj m _ _ (by omega)
    · exact Set.empty_disjoint _
  rw [Set.ncard_union_eq d1 (f0.union (F_finite m h)) (F_finite m (h + 1)),
    Set.ncard_union_eq d0 f0 (F_finite m h)]
  push_cast
  split_ifs <;> simp



/-- cumulative counts -/
def P : ℕ → ℤ → ℤ
  | 0, x => if 0 ≤ x then 1 else 0
  | m + 1, x => P m (x - 1) + P m x + P m (x + 1)

theorem P_sub : ∀ m (x : ℤ), P m x - P m (x - 1) = T m x
  | 0, x => by
    simp only [P, T]
    rcases lt_trichotomy x 0 with h | h | h
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
    · subst h; norm_num
    · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)]; ring
  | m + 1, x => by
    have h1 := P_sub m (x - 1)
    have h2 := P_sub m x
    have h3 := P_sub m (x + 1)
    simp only [P, T]
    rw [show x - 1 + 1 = x by ring, show x - 1 - 1 = x - 2 by ring] 
    rw [show x + 1 - 1 = x by ring] at h3
    rw [show x - 1 - 1 = x - 2 by ring] at h1
    linear_combination h1 + h2 + h3

def W (m h : ℕ) : ℤ := P m ((h : ℤ) + 1) - P m (-(h : ℤ) - 1)

theorem W_zero (h : ℕ) : W 0 h = 1 := by
  simp only [W, P]
  rw [if_pos (by omega), if_neg (by omega)]; ring

theorem W_succ (m h : ℕ) :
    W (m + 1) h = (if 1 ≤ h then W m (h - 1) else 0) + W m h + W m (h + 1) := by
  simp only [W, P]
  split_ifs with hh
  · push_cast [hh]
    ring_nf
  · have : h = 0 := by omega
    subst this
    push_cast
    ring_nf


theorem F_ncard : ∀ m h, ((F m h).ncard : ℤ) = W m h
  | 0, h => by rw [F_zero, W_zero, Set.ncard_singleton]; rfl
  | m + 1, h => by
    rw [F_ncard_succ, W_succ, F_ncard m h, F_ncard m (h + 1)]
    split_ifs
    · rw [F_ncard m (h - 1)]
    · rfl

theorem A_eq (m : ℕ) : A m = W m 0 + W m 2 := by
  have e1 := P_sub m 1
  have e0 := P_sub m 0
  have e3 := P_sub m 3
  have e2 := P_sub m 2
  have em1 := P_sub m (-1)
  have em2 := P_sub m (-2)
  have s1 := T_neg m 1
  have s2 := T_neg m 2
  simp only [A, W]
  norm_num at e1 e0 e3 e2 em1 em2 s1 s2 ⊢
  linear_combination -(e1 + e0) - (e3 + e2 + e1 + e0 + em1 + em2) - s1 - s2

theorem walks_eq (m : ℕ) :
    OMA.S_oeis_a026135.walks (m + 1) = Fin.cons 1 '' (F m 0 ∪ F m 2) := by
  ext s
  simp only [OMA.S_oeis_a026135.walks, Set.mem_image, Set.mem_union]
  constructor
  · rintro ⟨h0, h1, h2⟩
    have hs0 : s 0 = 1 := h0 0 rfl
    have hstep : |(s 1 : ℤ) - (s 0 : ℤ)| = 1 := h1 0 1 (by simp) (by simp)
    have htail : ∀ i : Fin m, |((Fin.tail s) i.succ : ℤ) - ((Fin.tail s) i.castSucc : ℤ)| ≤ 1 := by
      intro i
      show |((s i.succ.succ : ℕ) : ℤ) - ((s i.castSucc.succ : ℕ) : ℤ)| ≤ 1
      exact h2 i.castSucc.succ i.succ.succ (by simp) (by simp)
    refine ⟨Fin.tail s, ?_, ?_⟩
    · rw [hs0] at hstep
      have ht0 : Fin.tail s 0 = s 1 := rfl
      rcases abs_eq (zero_le_one' ℤ) |>.mp hstep with e | e
      · right; exact ⟨by rw [ht0]; omega, htail⟩
      · left; exact ⟨by rw [ht0]; omega, htail⟩
    · calc (Fin.cons 1 (Fin.tail s) : Fin (m + 1 + 1) → ℕ) = Fin.cons (s 0) (Fin.tail s) := by rw [hs0]
        _ = s := Fin.cons_self_tail s
  · rintro ⟨t, ht, rfl⟩
    have ht0 : t 0 = 0 ∨ t 0 = 2 := by
      rcases ht with ht | ht
      · exact Or.inl ht.1
      · exact Or.inr ht.1
    have hst : ∀ i : Fin m, |(t i.succ : ℤ) - (t i.castSucc : ℤ)| ≤ 1 := by
      rcases ht with ht | ht <;> exact ht.2
    refine ⟨fun i hi => ?_, fun i j hij hj => ?_, fun i j hij hj => ?_⟩
    · rw [show i = 0 from Fin.ext (by simp [hi])]; rfl
    · have hi0 : i = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      have hj1 : j = 1 := Fin.ext (by simp; omega)
      subst hi0; subst hj1
      simp only [Fin.cons_zero, Fin.cons_one]
      rcases ht0 with e | e <;> rw [e] <;> norm_num
    · obtain ⟨jv, hjv⟩ := j
      obtain ⟨iv, hiv⟩ := i
      simp only at hij hj
      subst hij
      obtain ⟨k, rfl⟩ : ∃ k, iv = k + 1 := ⟨iv - 1, by omega⟩
      have hk : k < m := by omega
      have := hst ⟨k, hk⟩
      have e1 : (⟨k + 1 + 1, hjv⟩ : Fin (m + 1 + 1)) = (Fin.succ (Fin.succ ⟨k, hk⟩)) := rfl
      have e2 : (⟨k + 1, hiv⟩ : Fin (m + 1 + 1)) = (Fin.succ (Fin.castSucc ⟨k, hk⟩)) := rfl
      rw [e1, e2, Fin.cons_succ, Fin.cons_succ]
      exact this

theorem a_succ (m : ℕ) : OMA.S_oeis_a026135.a (m + 1) = A m := by
  rw [A_eq, OMA.S_oeis_a026135.a, walks_eq, Set.ncard_image_of_injective]
  · rw [Set.ncard_union_eq (F_disj m 0 2 (by omega)) (F_finite m 0) (F_finite m 2)]
    push_cast
    rw [F_ncard, F_ncard]
  · intro x y hxy
    exact Fin.cons_right_injective (α := fun _ => ℕ) 1 hxy

theorem main_proof : type_of% @OMA.S_oeis_a026135.main := by
  intro n hn
  rcases eq_or_lt_of_le hn with h3 | h4
  · subst h3
    simp only [show (3:ℕ) - 1 = 1 + 1 by rfl, show (3:ℕ) - 2 = 0 + 1 by rfl,
      show (3:ℕ) - 3 = 0 by rfl]
    rw [show (3 : ℕ) = 2 + 1 by rfl, a_succ, a_succ, a_succ]
    norm_num [A, T]
  · obtain ⟨M, rfl⟩ : ∃ M, n = M + 4 := ⟨n - 4, by omega⟩
    rw [show M + 4 - 1 = (M + 2) + 1 by omega, show M + 4 - 2 = (M + 1) + 1 by omega,
      show M + 4 - 3 = M + 1 by omega, a_succ, a_succ, a_succ]
    have := A_rec M
    rw [show M + 4 = (M + 3) + 1 by omega, a_succ]
    exact this

end OMA.A026135Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a026135.main := OMA.A026135Proof.main_proof
