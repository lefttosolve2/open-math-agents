import OMAStatements.S_mo_191526

-- Reduction mo-191526.R1 of Families of Sets with Two Intersection Numbers
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved here (moment / sum-of-squares argument): a two-intersection family reaching the Delsarte
-- bound (196 blocks on 49 points, resp. 105 blocks on 21 points) is a 2-design: every pair of
-- distinct points lies in exactly 13 (resp. 39) blocks. With r_p the replication numbers and
-- l_pq the pair numbers, sum_pq (a(l_pq - α - β[p=q]) - d(r_p - r0) - d(r_q - r0))^2
-- = -m sum_p (r_p - r0)^2 (a,d,m = 4,1,30 resp. 13,8,16), forcing r = r0 and l = α.
-- Any larger family contains such a subfamily. The remaining steps are the nonexistence of
-- these quasi-symmetric designs: H1 is the 2-(49,13,13) design with intersections 1, 4
-- (open), H2 the complement of a quasi-symmetric 2-(21,8,14) design (known not to exist).

namespace OMA.R_mo_191526_R1

open OMA.S_mo_191526 Finset

/-- No quasi-symmetric 2-(49,13,13) design with block intersections 1 and 4. -/
def H1 : Prop :=
  ∀ F : Finset (Finset (Fin 49)), TwoIntersecting 49 13 1 4 F → F.card = 196 →
    (∀ p q : Fin 49, p ≠ q → (F.filter (fun A => p ∈ A ∧ q ∈ A)).card = 13) → False

/-- No quasi-symmetric 2-(21,13,39) design with block intersections 7 and 9
(complements: a quasi-symmetric 2-(21,8,14) design). -/
def H2 : Prop :=
  ∀ F : Finset (Finset (Fin 21)), TwoIntersecting 21 13 7 9 F → F.card = 105 →
    (∀ p q : Fin 21, p ≠ q → (F.filter (fun A => p ∈ A ∧ q ∈ A)).card = 39) → False

lemma card_inter_eq {n : ℕ} (A B : Finset (Fin n)) :
    ((A ∩ B).card : ℤ) = ∑ p, (if p ∈ A then (1 : ℤ) else 0) * (if p ∈ B then (1 : ℤ) else 0) := by
  simp only [← ite_and, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_boole]
  congr 2
  ext p; simp [and_comm]

lemma card_eq {n : ℕ} (A : Finset (Fin n)) : (A.card : ℤ) = ∑ p, (if p ∈ A then (1 : ℤ) else 0) := by
  have := card_inter_eq A A
  simp only [Finset.inter_self] at this
  rw [this]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

lemma swap4 {α β γ δ : Type*} (f : α → β → γ → δ → ℤ) (s : Finset α) (t : Finset β)
    (u : Finset γ) (v : Finset δ) :
    ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, ∑ d ∈ v, f a b c d =
      ∑ c ∈ u, ∑ d ∈ v, ∑ a ∈ s, ∑ b ∈ t, f a b c d := by
  calc _ = ∑ a ∈ s, ∑ c ∈ u, ∑ b ∈ t, ∑ d ∈ v, f a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c ∈ u, ∑ a ∈ s, ∑ b ∈ t, ∑ d ∈ v, f a b c d := Finset.sum_comm
    _ = ∑ c ∈ u, ∑ a ∈ s, ∑ d ∈ v, ∑ b ∈ t, f a b c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- moments of a two-intersection family -/
lemma moments {n k x y : ℕ} (F : Finset (Finset (Fin n))) (hF : TwoIntersecting n k x y F) :
    let r : Fin n → ℤ := fun p => ∑ A ∈ F, (if p ∈ A then (1 : ℤ) else 0)
    let l : Fin n → Fin n → ℤ := fun p q => ∑ A ∈ F, (if p ∈ A then (1 : ℤ) else 0) * (if q ∈ A then (1 : ℤ) else 0)
    (∑ p, r p = k * F.card) ∧ (∀ p, ∑ q, l p q = k * r p) ∧ (∀ q, ∑ p, l p q = k * r q) ∧
    (∀ p, l p p = r p) ∧
    (∑ p, ∑ q, l p q ^ 2 = ((x : ℤ) + y) * ∑ p, r p ^ 2 - (x : ℤ) * y * (F.card : ℤ) ^ 2
        + ((k : ℤ) ^ 2 - ((x : ℤ) + y) * k + (x : ℤ) * y) * F.card) := by
  intro r l
  have hk : ∀ A ∈ F, ∑ p, (if p ∈ A then (1 : ℤ) else 0) = (k : ℤ) := fun A hA => by
    rw [← card_eq, hF.1 A hA]
  have hii : ∀ (A : Finset (Fin n)) (p : Fin n), (if p ∈ A then (1 : ℤ) else 0) * (if p ∈ A then (1 : ℤ) else 0) = (if p ∈ A then (1 : ℤ) else 0) := fun A p => by
    split_ifs <;> simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [r]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl hk]
    simp [mul_comm]
  · intro p
    simp only [l, r]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [← Finset.mul_sum, hk A hA, mul_comm]
  · intro q
    simp only [l, r]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [← Finset.sum_mul, hk A hA, mul_comm]
  · intro p
    simp only [l, r, hii]
  · -- sum of squares
    have h1 : ∑ p, ∑ q, l p q ^ 2 = ∑ A ∈ F, ∑ B ∈ F, (∑ p, (if p ∈ A then (1 : ℤ) else 0) * (if p ∈ B then (1 : ℤ) else 0)) ^ 2 := by
      have e1 : ∀ p q, l p q ^ 2 = ∑ A ∈ F, ∑ B ∈ F, ((if p ∈ A then (1 : ℤ) else 0) * (if p ∈ B then (1 : ℤ) else 0)) * ((if q ∈ A then (1 : ℤ) else 0) * (if q ∈ B then (1 : ℤ) else 0)) :=
        fun p q => by
          simp only [l, sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by ring
      have e2 : ∀ A B : Finset (Fin n), (∑ p,(if p ∈ A then (1 : ℤ) else 0) * (if p ∈ B then (1 : ℤ) else 0)) ^ 2 =
          ∑ p, ∑ q, ((if p ∈ A then (1 : ℤ) else 0) * (if p ∈ B then (1 : ℤ) else 0)) * ((if q ∈ A then (1 : ℤ) else 0) * (if q ∈ B then (1 : ℤ) else 0)) := fun A B => by
        rw [sq, Finset.sum_mul_sum]
      simp only [e1, e2]
      exact swap4 _ _ _ _ _
    have h2 : ∑ p, r p ^ 2 = ∑ A ∈ F, ∑ B ∈ F, (∑ p, (if p ∈ A then (1 : ℤ) else 0) * (if p ∈ B then (1 : ℤ) else 0)) := by
      simp only [r, sq, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.sum_comm]
    have h3 : ∀ A ∈ F, ∀ B ∈ F, (∑ p, (if p ∈ A then (1 : ℤ) else 0) * (if p ∈ B then (1 : ℤ) else 0)) ^ 2 =
        ((x : ℤ) + y) * (∑ p, (if p ∈ A then (1 : ℤ) else 0) * (if p ∈ B then (1 : ℤ) else 0)) - (x : ℤ) * y +
          (if A = B then ((k : ℤ) ^ 2 - ((x : ℤ) + y) * k + (x : ℤ) * y) else 0) := by
      intro A hA B hB
      rw [← card_inter_eq]
      split_ifs with hAB
      · subst hAB; rw [Finset.inter_self, hF.1 A hA]; ring
      · rcases hF.2 A hA B hB hAB with h | h <;> rw [h] <;> ring
    have hite : ∑ A ∈ F, ∑ B ∈ F, (if A = B then ((k : ℤ) ^ 2 - ((x : ℤ) + y) * k + (x : ℤ) * y)
        else 0) = ((k : ℤ) ^ 2 - ((x : ℤ) + y) * k + (x : ℤ) * y) * F.card := by
      rw [Finset.sum_congr rfl (g := fun _ => ((k : ℤ) ^ 2 - ((x : ℤ) + y) * k + (x : ℤ) * y))
        (fun A hA => by simp [Finset.sum_ite_eq F A, hA])]
      simp [mul_comm]
    rw [h1, h2]
    rw [Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun B hB => h3 A hA B hB]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hite, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    ring

lemma expand {n : ℕ} (r : Fin n → ℤ) (l : Fin n → Fin n → ℤ) (k : ℤ)
    (hrow : ∀ p, ∑ q, l p q = k * r p) (hcol : ∀ q, ∑ p, l p q = k * r q)
    (hdiag : ∀ p, l p p = r p) (a d β c0 : ℤ) :
    ∑ p, ∑ q, (a * l p q - a * β * (if p = q then 1 else 0) - d * r p - d * r q - c0) ^ 2 =
      a ^ 2 * (∑ p, ∑ q, l p q ^ 2) + a ^ 2 * β ^ 2 * n + 2 * n * d ^ 2 * (∑ p, r p ^ 2)
      + (n : ℤ) ^ 2 * c0 ^ 2 - 2 * a ^ 2 * β * (∑ p, r p) - 4 * a * d * k * (∑ p, r p ^ 2)
      - 2 * a * c0 * k * (∑ p, r p) + 4 * a * β * d * (∑ p, r p) + 2 * a * β * c0 * n
      + 2 * d ^ 2 * (∑ p, r p) ^ 2 + 4 * n * d * c0 * (∑ p, r p) := by
  have hterm : ∀ p q, (a * l p q - a * β * (if p = q then 1 else 0) - d * r p - d * r q - c0) ^ 2
      = a ^ 2 * l p q ^ 2 + a ^ 2 * β ^ 2 * (if p = q then 1 else 0) + d ^ 2 * r p ^ 2
        + d ^ 2 * r q ^ 2 + c0 ^ 2 - 2 * a ^ 2 * β * (if p = q then l p p else 0)
        - 2 * a * d * (l p q * r p) - 2 * a * d * (l p q * r q) - 2 * a * c0 * l p q
        + 2 * a * β * d * (if p = q then r p else 0) + 2 * a * β * d * (if p = q then r p else 0)
        + 2 * a * β * c0 * (if p = q then 1 else 0)
        + 2 * d ^ 2 * (r p * r q) + 2 * d * c0 * r p + 2 * d * c0 * r q := by
    intro p q
    split_ifs with h
    · subst h; ring
    · ring
  simp only [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hdiag]
  have e1 : ∑ p, ∑ q, l p q * r p = k * ∑ p, r p ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_mul, hrow]; ring
  have e2 : ∑ p, ∑ q, l p q * r q = k * ∑ p, r p ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_mul, hcol]; ring
  have e3 : ∑ p, ∑ q, l p q = k * ∑ p, r p := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => hrow p
  have e4 : ∑ p, ∑ q, r p * r q = (∑ p, r p) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
  have e5 : ∑ i, r i * ∑ j, r j = (∑ i, r i) ^ 2 := by rw [sq, Finset.sum_mul]
  rw [e1, e2, e3, e5]
  ring

lemma force {n : ℕ} (r : Fin n → ℤ) (l : Fin n → Fin n → ℤ) (k b x y c : ℤ)
    (hrow : ∀ p, ∑ q, l p q = k * r p) (hcol : ∀ q, ∑ p, l p q = k * r q)
    (hdiag : ∀ p, l p p = r p) (hRs : ∑ p, r p = k * b)
    (hL2 : ∑ p, ∑ q, l p q ^ 2 = (x + y) * ∑ p, r p ^ 2 - x * y * b ^ 2 + c * b)
    (a d β c0 r0 α m : ℤ) (hm : 0 < m) (ha : a ≠ 0) (hα : a * α = 2 * d * r0 + c0)
    (hid : ∀ Rr : ℤ, a ^ 2 * ((x + y) * Rr - x * y * b ^ 2 + c * b) + a ^ 2 * β ^ 2 * n
      + 2 * n * d ^ 2 * Rr + (n : ℤ) ^ 2 * c0 ^ 2 - 2 * a ^ 2 * β * (k * b) - 4 * a * d * k * Rr
      - 2 * a * c0 * k * (k * b) + 4 * a * β * d * (k * b) + 2 * a * β * c0 * n
      + 2 * d ^ 2 * (k * b) ^ 2 + 4 * n * d * c0 * (k * b)
      = -m * (Rr - 2 * r0 * (k * b) + n * r0 ^ 2)) :
    (∀ p, r p = r0) ∧ ∀ p q, p ≠ q → l p q = α := by
  have hQ := expand r l k hrow hcol hdiag a d β c0
  rw [hL2, hRs, hid] at hQ
  have hE : ∑ p, (r p - r0) ^ 2 = ∑ p, r p ^ 2 - 2 * r0 * (k * b) + n * r0 ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hRs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [← hE] at hQ
  have hQ0 : 0 ≤ ∑ p, ∑ q, (a * l p q - a * β * (if p = q then 1 else 0) - d * r p - d * r q
      - c0) ^ 2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE0 : 0 ≤ ∑ p, (r p - r0) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hEz : ∑ p, (r p - r0) ^ 2 = 0 := by nlinarith
  have hQz : ∑ p, ∑ q, (a * l p q - a * β * (if p = q then 1 else 0) - d * r p - d * r q
      - c0) ^ 2 = 0 := by nlinarith
  have hr : ∀ p, r p = r0 := by
    intro p
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 hEz p
      (Finset.mem_univ _)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    linarith
  refine ⟨hr, fun p q hpq => ?_⟩
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).1 hQz p (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 h1 q
    (Finset.mem_univ _)
  have h3 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  rw [if_neg hpq, hr p, hr q] at h3
  have : a * l p q = a * α := by linarith
  exact mul_left_cancel₀ ha this

lemma l_eq_card {n : ℕ} (F : Finset (Finset (Fin n))) (p q : Fin n) :
    ∑ A ∈ F, (if p ∈ A then (1 : ℤ) else 0) * (if q ∈ A then (1 : ℤ) else 0) = ((F.filter (fun A => p ∈ A ∧ q ∈ A)).card : ℤ) := by
  simp only [← ite_and, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_boole]
  simp only [and_comm]

lemma two_sub {n k x y : ℕ} {F G : Finset (Finset (Fin n))} (hGF : G ⊆ F)
    (hF : TwoIntersecting n k x y F) : TwoIntersecting n k x y G :=
  ⟨fun A hA => hF.1 A (hGF hA), fun A hA B hB h => hF.2 A (hGF hA) B (hGF hB) h⟩

lemma design49 (F : Finset (Finset (Fin 49))) (hF : TwoIntersecting 49 13 1 4 F)
    (hb : F.card = 196) :
    ∀ p q : Fin 49, p ≠ q → (F.filter (fun A => p ∈ A ∧ q ∈ A)).card = 13 := by
  obtain ⟨hRs, hrow, hcol, hdiag, hL2⟩ := moments F hF
  rw [hb] at hRs hL2
  have := force _ _ 13 196 1 4 108 hrow hcol hdiag (by simpa using hRs) (by simpa using hL2)
    4 1 39 (-52) 52 13 30 (by norm_num) (by norm_num) (by norm_num) (fun Rr => by push_cast; ring)
  intro p q hpq
  have h := this.2 p q hpq
  simp only [l_eq_card] at h
  exact_mod_cast h

lemma design21 (F : Finset (Finset (Fin 21))) (hF : TwoIntersecting 21 13 7 9 F)
    (hb : F.card = 105) :
    ∀ p q : Fin 21, p ≠ q → (F.filter (fun A => p ∈ A ∧ q ∈ A)).card = 39 := by
  obtain ⟨hRs, hrow, hcol, hdiag, hL2⟩ := moments F hF
  rw [hb] at hRs hL2
  have := force _ _ 13 105 7 9 24 hrow hcol hdiag (by simpa using hRs) (by simpa using hL2)
    13 8 26 (-533) 65 39 16 (by norm_num) (by norm_num) (by norm_num) (fun Rr => by push_cast; ring)
  intro p q hpq
  have h := this.2 p q hpq
  simp only [l_eq_card] at h
  exact_mod_cast h

theorem main : H1 → H2 → type_of% @OMA.S_mo_191526.main := by
  intro H1 H2
  refine ⟨fun F hF => ?_, fun F hF => ?_⟩
  · by_contra hc
    obtain ⟨G, hGF, hG⟩ := Finset.exists_subset_card_eq (s := F) (n := 196) (by omega)
    exact H1 G (two_sub hGF hF) hG (design49 G (two_sub hGF hF) hG)
  · by_contra hc
    obtain ⟨G, hGF, hG⟩ := Finset.exists_subset_card_eq (s := F) (n := 105) (by omega)
    exact H2 G (two_sub hGF hF) hG (design21 G (two_sub hGF hF) hG)

end OMA.R_mo_191526_R1
