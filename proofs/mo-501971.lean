import OMAStatements.S_mo_501971
import Mathlib

namespace OMA.P_mo_501971

open OMA.S_mo_501971

theorem foldl_aux {N : Nat} (f : Fin N → Int) : ∀ (l : List (Fin N)) (c : Int),
    l.foldl (fun acc j => acc + f j) c = c + (l.map f).sum := by
  intro l
  induction l with
  | nil => intro c; simp
  | cons x l ih => intro c; simp only [List.foldl, ih, List.map_cons, List.sum_cons]; ring

theorem foldl_eq {N : Nat} (f : Fin N → Int) :
    (List.finRange N).foldl (fun acc j => acc + f j) 0 = ∑ j, f j := by
  rw [foldl_aux, zero_add, Fin.sum_univ_def]

theorem norm_eq (N : Nat) (r a : Fin N → Nat) (R p q : Nat) :
    knNormSq N r a R p q = ∑ j, wTerm r a R p q j := foldl_eq _

theorem mom_eq (N : Nat) (r a : Fin N → Nat) (R p q : Nat) :
    knMomentNum N r a R p q = ∑ j, (r j : Int) * wTerm r a R p q j := foldl_eq _

theorem sec_eq (N : Nat) (r a : Fin N → Nat) (R p q : Nat) :
    knSecondNum N r a R p q = ∑ j, (r j : Int) * (r j : Int) * wTerm r a R p q j := foldl_eq _

theorem w_nonneg {N : Nat} (r a : Fin N → Nat) (R p q : Nat) (j : Fin N) :
    0 ≤ wTerm r a R p q j := by
  unfold wTerm; positivity

theorem w_zero {N : Nat} (r a : Fin N → Nat) (R p q : Nat) (j : Fin N) (h : a j = 0) :
    wTerm r a R p q j = 0 := by
  unfold wTerm; simp [h]

theorem w_pos {N : Nat} (r a : Fin N → Nat) (R p q : Nat) (j : Fin N) (h : 0 < a j)
    (hp : 0 < p) (hq : 0 < q) : 0 < wTerm r a R p q j := by
  unfold wTerm
  have h1 : (0 : Int) < a j := by exact_mod_cast h
  have h2 : (0 : Int) < p := by exact_mod_cast hp
  have h3 : (0 : Int) < q := by exact_mod_cast hq
  positivity

theorem var_id {N : Nat} (W x : Fin N → Int) :
    2 * ((∑ j, x j * x j * W j) * (∑ j, W j) - (∑ j, x j * W j) * (∑ j, x j * W j)) =
      ∑ j, ∑ k, W j * W k * (x j - x k) ^ 2 := by
  have e1 : (∑ j, x j * x j * W j) * (∑ j, W j) = ∑ j, ∑ k, x j * x j * W j * W k :=
    Finset.sum_mul_sum _ _ _ _
  have e2 : (∑ j, x j * W j) * (∑ j, x j * W j) = ∑ j, ∑ k, x j * W j * (x k * W k) :=
    Finset.sum_mul_sum _ _ _ _
  have e3 : ∑ j, ∑ k, x j * x j * W j * W k = ∑ j, ∑ k, x k * x k * W k * W j :=
    Finset.sum_comm
  calc 2 * ((∑ j, x j * x j * W j) * (∑ j, W j) - (∑ j, x j * W j) * (∑ j, x j * W j))
      = (∑ j, ∑ k, x j * x j * W j * W k) + (∑ j, ∑ k, x k * x k * W k * W j)
          - 2 * ∑ j, ∑ k, x j * W j * (x k * W k) := by rw [← e3, ← e1, ← e2]; ring
    _ = ∑ j, ∑ k, W j * W k * (x j - x k) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring

theorem mono_id {N : Nat} (U V x : Fin N → Int) :
    2 * ((∑ j, x j * V j) * (∑ j, U j) - (∑ j, x j * U j) * (∑ j, V j)) =
      ∑ j, ∑ k, (x j - x k) * (V j * U k - U j * V k) := by
  have eA : (∑ j, x j * V j) * (∑ j, U j) = ∑ j, ∑ k, x j * V j * U k :=
    Finset.sum_mul_sum _ _ _ _
  have eB : (∑ j, x j * U j) * (∑ j, V j) = ∑ j, ∑ k, x j * U j * V k :=
    Finset.sum_mul_sum _ _ _ _
  have e4 : ∑ j, ∑ k, x j * V j * U k = ∑ j, ∑ k, x k * V k * U j := Finset.sum_comm
  have e5 : ∑ j, ∑ k, x j * U j * V k = ∑ j, ∑ k, x k * U k * V j := Finset.sum_comm
  calc 2 * ((∑ j, x j * V j) * (∑ j, U j) - (∑ j, x j * U j) * (∑ j, V j))
      = (∑ j, ∑ k, x j * V j * U k) + (∑ j, ∑ k, x k * V k * U j)
          - (∑ j, ∑ k, x j * U j * V k) - (∑ j, ∑ k, x k * U k * V j) := by
        rw [← e4, ← e5, ← eA, ← eB]; ring
    _ = ∑ j, ∑ k, (x j - x k) * (V j * U k - U j * V k) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring

theorem key (A B p1 q1 p2 q2 : Int) (hA : 0 ≤ A) (hB : 0 ≤ B) (hp1 : 0 ≤ p1) (hq1 : 0 ≤ q1)
    (hp2 : 0 ≤ p2) (hq2 : 0 ≤ q2) (h : p1 * q2 ≤ p2 * q1) (rj rk R : Nat) (h1 : rk ≤ rj)
    (h2 : rj ≤ R) :
    A * p1 ^ (2 * rj) * q1 ^ (2 * (R - rj)) * (B * p2 ^ (2 * rk) * q2 ^ (2 * (R - rk))) ≤
      A * p2 ^ (2 * rj) * q2 ^ (2 * (R - rj)) * (B * p1 ^ (2 * rk) * q1 ^ (2 * (R - rk))) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h2
  rw [show rk + d + e - (rk + d) = e by omega, show rk + d + e - rk = d + e by omega]
  have hC : 0 ≤ A * B * p1 ^ (2 * rk) * p2 ^ (2 * rk) * q1 ^ (2 * e) * q2 ^ (2 * e) := by
    positivity
  have hl : A * p1 ^ (2 * (rk + d)) * q1 ^ (2 * e) * (B * p2 ^ (2 * rk) * q2 ^ (2 * (d + e))) =
      (A * B * p1 ^ (2 * rk) * p2 ^ (2 * rk) * q1 ^ (2 * e) * q2 ^ (2 * e)) *
        (p1 * q2) ^ (2 * d) := by ring
  have hr : A * p2 ^ (2 * (rk + d)) * q2 ^ (2 * e) * (B * p1 ^ (2 * rk) * q1 ^ (2 * (d + e))) =
      (A * B * p1 ^ (2 * rk) * p2 ^ (2 * rk) * q1 ^ (2 * e) * q2 ^ (2 * e)) *
        (p2 * q1) ^ (2 * d) := by ring
  rw [hl, hr]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) hC

theorem Dpow (D p q : Nat) (hD : 0 < D) (h : p * D < q) :
    ∀ k, 1 ≤ k → D * p ^ k ≤ q ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simp; nlinarith
  | succ k hk ih =>
    have hpq : p ≤ q := by nlinarith
    calc D * p ^ (k + 1) = (D * p ^ k) * p := by ring
      _ ≤ q ^ k * p := Nat.mul_le_mul_right _ ih
      _ ≤ q ^ k * q := Nat.mul_le_mul_left _ hpq
      _ = q ^ (k + 1) := by ring

theorem part1 (N R : Nat) (r a : Fin N → Nat) (hR : ∀ j, r j ≤ R) (ha : ∃ j, 0 < a j) :
      (∀ p q : Nat, 0 < p → 0 < q →
        0 < knNormSq N r a R p q ∧
        knMomentNum N r a R p q * knMomentNum N r a R p q ≤
          knSecondNum N r a R p q * knNormSq N r a R p q ∧
        (knMomentNum N r a R p q * knMomentNum N r a R p q =
          knSecondNum N r a R p q * knNormSq N r a R p q ↔
          ∀ j k : Fin N, 0 < a j → 0 < a k → r j = r k)) ∧
      (∀ p₁ q₁ p₂ q₂ : Nat, 0 < p₁ → 0 < q₁ → 0 < p₂ → 0 < q₂ → p₁ * q₂ ≤ p₂ * q₁ →
        knMomentNum N r a R p₁ q₁ * knNormSq N r a R p₂ q₂ ≤
          knMomentNum N r a R p₂ q₂ * knNormSq N r a R p₁ q₁) ∧
      (∀ r₀ : Nat, (∀ j, 0 < a j → r j = r₀) →
        ∀ p q : Nat, 0 < p → 0 < q →
          knMomentNum N r a R p q = (r₀ : Int) * knNormSq N r a R p q ∧
          -knMomentNum N r a R p q = -(r₀ : Int) * knNormSq N r a R p q) ∧
      (∀ rMin : Nat, (∀ j, 0 < a j → rMin ≤ r j) → (∃ j, 0 < a j ∧ r j = rMin) →
        (∀ p q : Nat, 0 < p → 0 < q →
          (rMin : Int) * knNormSq N r a R p q ≤ knMomentNum N r a R p q) ∧
        (∀ e₁ e₂ : Nat, 0 < e₁ → 0 < e₂ →
          ∃ D : Nat, 0 < D ∧
            ∀ p q : Nat, 0 < p → 0 < q → p * D < q →
              (e₂ : Int) * (knMomentNum N r a R p q - (rMin : Int) * knNormSq N r a R p q) <
                (e₁ : Int) * knNormSq N r a R p q)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- positivity, variance, equality case
    intro p q hp hq
    rw [norm_eq, mom_eq, sec_eq]
    set W := wTerm r a R p q with hW
    set x : Fin N → Int := fun j => (r j : Int) with hx
    have hv := var_id W x
    have hterm : ∀ j k, 0 ≤ W j * W k * (x j - x k) ^ 2 := fun j k => by
      have := w_nonneg r a R p q j
      have := w_nonneg r a R p q k
      positivity
    have hsum : 0 ≤ ∑ j, ∑ k, W j * W k * (x j - x k) ^ 2 :=
      Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun k _ => hterm j k))
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨j0, hj0⟩ := ha
      have h0 : 0 < W j0 := w_pos r a R p q j0 hj0 hp hq
      calc (0 : Int) < W j0 := h0
        _ ≤ ∑ j, W j := Finset.single_le_sum (fun j _ => w_nonneg r a R p q j)
            (Finset.mem_univ j0)
    · simp only [hx] at hv hsum
      linarith
    · constructor
      · intro heq j k hj hk
        have hz : ∑ j, ∑ k, W j * W k * (x j - x k) ^ 2 = 0 := by
          simp only [hx] at hv ⊢
          linarith
        rw [Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ => Finset.sum_nonneg (fun k _ => hterm j k))] at hz
        have hz2 := hz j (Finset.mem_univ _)
        rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hterm j k)] at hz2
        have hz3 := hz2 k (Finset.mem_univ _)
        have h1 : 0 < W j := w_pos r a R p q j hj hp hq
        have h2 : 0 < W k := w_pos r a R p q k hk hp hq
        have h4 : (x j - x k) ^ 2 = 0 := by
          rcases mul_eq_zero.mp hz3 with h | h
          · exact absurd h (by positivity)
          · exact h
        have h5 : x j = x k := by nlinarith [sq_nonneg (x j - x k)]
        simp only [hx] at h5
        exact_mod_cast h5
      · intro hall
        have hz : ∑ j, ∑ k, W j * W k * (x j - x k) ^ 2 = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          apply Finset.sum_eq_zero
          intro k _
          by_cases hj : a j = 0
          · rw [hW, w_zero r a R p q j hj]; ring
          by_cases hk : a k = 0
          · rw [hW, w_zero r a R p q k hk]; ring
          have := hall j k (Nat.pos_of_ne_zero hj) (Nat.pos_of_ne_zero hk)
          simp [hx, this]
        simp only [hx] at hv hz
        linarith
  · -- monotonicity
    intro p1 q1 p2 q2 hp1 hq1 hp2 hq2 h
    rw [norm_eq, mom_eq, norm_eq, mom_eq]
    have hm := mono_id (wTerm r a R p1 q1) (wTerm r a R p2 q2) (fun j => (r j : Int))
    have hint : ((p1 : Int) * q2 ≤ (p2 : Int) * q1) := by exact_mod_cast h
    have hterm : ∀ j k, 0 ≤ ((r j : Int) - r k) *
        (wTerm r a R p2 q2 j * wTerm r a R p1 q1 k - wTerm r a R p1 q1 j * wTerm r a R p2 q2 k) := by
      intro j k
      simp only [wTerm]
      rcases le_total (r k) (r j) with hjk | hjk
      · have := key (a j) (a k) p1 q1 p2 q2 (by positivity) (by positivity) (by positivity)
          (by positivity) (by positivity) (by positivity) hint (r j) (r k) R hjk (hR j)
        have h0 : (0 : Int) ≤ (r j : Int) - r k := by
          have : (r k : Int) ≤ r j := by exact_mod_cast hjk
          linarith
        exact mul_nonneg h0 (by linarith)
      · have := key (a k) (a j) p1 q1 p2 q2 (by positivity) (by positivity) (by positivity)
          (by positivity) (by positivity) (by positivity) hint (r k) (r j) R hjk (hR k)
        have h0 : (r j : Int) - r k ≤ 0 := by
          have : (r j : Int) ≤ r k := by exact_mod_cast hjk
          linarith
        exact mul_nonneg_of_nonpos_of_nonpos h0 (by linarith)
    have hsum := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) =>
      Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => hterm j k))
    linarith
  · -- fixed point
    intro r0 hr0 p q _ _
    have e : knMomentNum N r a R p q = (r0 : Int) * knNormSq N r a R p q := by
      rw [norm_eq, mom_eq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : a j = 0
      · rw [w_zero r a R p q j hj]; ring
      · rw [hr0 j (Nat.pos_of_ne_zero hj)]
    exact ⟨e, by rw [e]; ring⟩
  · intro rMin hmin hex
    have lower : ∀ p q : Nat, (rMin : Int) * knNormSq N r a R p q ≤ knMomentNum N r a R p q := by
      intro p q
      rw [norm_eq, mom_eq, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : a j = 0
      · rw [w_zero r a R p q j hj]; simp
      · have h1 : (rMin : Int) ≤ r j := by exact_mod_cast hmin j (Nat.pos_of_ne_zero hj)
        exact mul_le_mul_of_nonneg_right h1 (w_nonneg r a R p q j)
    refine ⟨fun p q _ _ => lower p q, ?_⟩
    intro e1 e2 he1 he2
    obtain ⟨j0, hj0, hrj0⟩ := hex
    refine ⟨e2 * (∑ j, r j * a j) + 1, by omega, ?_⟩
    intro p q hp hq hpD
    set D := e2 * (∑ j, r j * a j) + 1 with hDdef
    have hD : 0 < D := by omega
    set B : Int := (p : Int) ^ (2 * rMin) * (q : Int) ^ (2 * (R - rMin)) with hB
    have hBpos : 0 < B := by
      have : (0 : Int) < p := by exact_mod_cast hp
      have : (0 : Int) < q := by exact_mod_cast hq
      positivity
    -- termwise bound
    have hterm : ∀ j, (D : Int) * (((r j : Int) - rMin) * wTerm r a R p q j) ≤
        ((r j * a j : Nat) : Int) * B := by
      intro j
      by_cases hj : a j = 0
      · rw [w_zero r a R p q j hj]; simp [hj]
      have hmj := hmin j (Nat.pos_of_ne_zero hj)
      rcases Nat.eq_or_lt_of_le hmj with he | hlt
      · rw [← he]; simp only [sub_self, zero_mul, mul_zero]; positivity
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
        have hRj := hR j
        have hpow := Dpow D p q hD hpD (2 * (d + 1)) (by omega)
        have hpowZ : (D : Int) * (p : Int) ^ (2 * (d + 1)) ≤ (q : Int) ^ (2 * (d + 1)) := by
          exact_mod_cast hpow
        have hw : wTerm r a R p q j = (a j : Int) * (p : Int) ^ (2 * rMin) *
            (q : Int) ^ (2 * (R - r j)) * (p : Int) ^ (2 * (d + 1)) := by
          unfold wTerm; rw [hd]; ring
        have hB' : B = (p : Int) ^ (2 * rMin) * (q : Int) ^ (2 * (R - r j)) *
            (q : Int) ^ (2 * (d + 1)) := by
          rw [hB, mul_assoc _ ((q : Int) ^ _), ← pow_add,
            show 2 * (R - r j) + 2 * (d + 1) = 2 * (R - rMin) by omega]
        have hc : (0 : Int) ≤ (a j : Int) * (p : Int) ^ (2 * rMin) * (q : Int) ^ (2 * (R - r j)) := by
          positivity
        have hdw : (D : Int) * wTerm r a R p q j ≤ (a j : Int) * B := by
          rw [hw, hB']
          have := mul_le_mul_of_nonneg_left hpowZ hc
          nlinarith
        have hrj : (0 : Int) ≤ (r j : Int) - rMin := by
          have : (rMin : Int) ≤ r j := by exact_mod_cast hmj
          linarith
        have hrj2 : (r j : Int) - rMin ≤ r j := by linarith
        have hab : (0 : Int) ≤ (a j : Int) * B := by positivity
        calc (D : Int) * (((r j : Int) - rMin) * wTerm r a R p q j)
            = ((r j : Int) - rMin) * ((D : Int) * wTerm r a R p q j) := by ring
          _ ≤ ((r j : Int) - rMin) * ((a j : Int) * B) := mul_le_mul_of_nonneg_left hdw hrj
          _ ≤ (r j : Int) * ((a j : Int) * B) := mul_le_mul_of_nonneg_right hrj2 hab
          _ = ((r j * a j : Nat) : Int) * B := by push_cast; ring
    have hdiff : knMomentNum N r a R p q - (rMin : Int) * knNormSq N r a R p q =
        ∑ j, ((r j : Int) - rMin) * wTerm r a R p q j := by
      rw [norm_eq, mom_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hsumb : (D : Int) * (knMomentNum N r a R p q - (rMin : Int) * knNormSq N r a R p q) ≤
        ((∑ j, r j * a j : Nat) : Int) * B := by
      rw [hdiff, Finset.mul_sum]
      push_cast
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      have := hterm j
      push_cast at this
      exact this
    have hNB : B ≤ knNormSq N r a R p q := by
      rw [norm_eq]
      have h1 : wTerm r a R p q j0 = (a j0 : Int) * B := by
        unfold wTerm; rw [hrj0, hB]; ring
      have h2 : B ≤ wTerm r a R p q j0 := by
        rw [h1]
        have : (1 : Int) ≤ a j0 := by exact_mod_cast hj0
        nlinarith
      exact le_trans h2 (Finset.single_le_sum (fun j _ => w_nonneg r a R p q j)
        (Finset.mem_univ j0))
    have hNpos : 0 ≤ knNormSq N r a R p q := le_trans hBpos.le hNB
    have he1' : (1 : Int) ≤ e1 := by exact_mod_cast he1
    have hDZ : (D : Int) = (e2 : Int) * ((∑ j, r j * a j : Nat) : Int) + 1 := by
      rw [hDdef]; push_cast; ring
    have hmain : (D : Int) * ((e2 : Int) * (knMomentNum N r a R p q -
        (rMin : Int) * knNormSq N r a R p q)) <
        (D : Int) * ((e1 : Int) * knNormSq N r a R p q) := by
      have he2' : (0 : Int) ≤ e2 := by positivity
      have s1 : (D : Int) * ((e2 : Int) * (knMomentNum N r a R p q -
          (rMin : Int) * knNormSq N r a R p q)) ≤
          (e2 : Int) * (((∑ j, r j * a j : Nat) : Int) * B) := by
        rw [show (D : Int) * ((e2 : Int) * (knMomentNum N r a R p q -
          (rMin : Int) * knNormSq N r a R p q)) = (e2 : Int) * ((D : Int) *
          (knMomentNum N r a R p q - (rMin : Int) * knNormSq N r a R p q)) by ring]
        exact mul_le_mul_of_nonneg_left hsumb he2'
      have s2 : (e2 : Int) * (((∑ j, r j * a j : Nat) : Int) * B) < (D : Int) * B := by
        rw [hDZ]; nlinarith
      have s3 : (D : Int) * B ≤ (D : Int) * ((e1 : Int) * knNormSq N r a R p q) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
      linarith
    exact lt_of_mul_lt_mul_left hmain (by positivity)

theorem part2 (M : Type) (n : Nat) (I : (M → Int) → Int) (vol : Int) (S H : M → Int)
    (hadd : ∀ u v : M → Int, I (fun x => u x + v x) = I u + I v)
    (hmul : ∀ c : Int, ∀ u : M → Int, I (fun x => c * u x) = c * I u)
    (hvol : I (fun _ => 1) = vol) :
      0 < factNat n ∧
      I (fun x => vol * S x - I S) = 0 ∧
      (∀ c : Int, futakiNum I vol S (fun x => H x + c) = futakiNum I vol S H) ∧
      (∀ cRe cIm Fval : Int, (factNat n : Int) * Fval = futakiNum I vol S H →
        (futakiNum I vol S (fun _ => cRe), futakiNum I vol S (fun x => H x + cIm)) =
          (0, (factNat n : Int) * Fval)) ∧
      (∀ s₀ : Int, (∀ x, S x = s₀) → futakiNum I vol S H = 0) := by
  have hconst : ∀ c : Int, I (fun _ => c) = c * vol := by
    intro c
    have := hmul c (fun _ => 1)
    simp only [mul_one] at this
    rw [this, hvol]
  have hzero : I (fun x => vol * S x - I S) = 0 := by
    have e : (fun x => vol * S x - I S) = (fun x => (fun y => vol * S y) x + (fun _ => -I S) x) := by
      funext x; ring
    rw [e, hadd, hmul, hconst]
    ring
  have hshift : ∀ c : Int, futakiNum I vol S (fun x => H x + c) = futakiNum I vol S H := by
    intro c
    unfold futakiNum
    have e : (fun x => (H x + c) * (vol * S x - I S)) =
        (fun x => (fun y => H y * (vol * S y - I S)) x +
          (fun y => c * (vol * S y - I S)) x) := by
      funext x; ring
    rw [e, hadd, hmul, hzero]
    ring
  have hconstH : ∀ c : Int, futakiNum I vol S (fun _ => c) = 0 := by
    intro c
    unfold futakiNum
    rw [hmul c (fun x => vol * S x - I S), hzero, mul_zero]
  refine ⟨?_, hzero, hshift, ?_, ?_⟩
  · induction n with
    | zero => simp [factNat]
    | succ n ih => simp only [factNat]; positivity
  · intro cRe cIm Fval hF
    rw [hconstH, hshift, hF]
  · intro s0 hs
    have hS : S = fun _ => s0 := funext hs
    have hIS : I S = s0 * vol := by rw [hS]; exact hconst s0
    unfold futakiNum
    have e : (fun x => H x * (vol * S x - I S)) = fun x => (0 : Int) * H x := by
      funext x; rw [hs x, hIS]; ring
    rw [e, hmul]; ring

end OMA.P_mo_501971

/-- Weighted Cauchy-Schwarz and pairwise-symmetrized sums for the Kempf-Ness parts, an explicit
`D = e₂ · Σ r_j a_j + 1` for the limit, and linearity of `I` for the Futaki parts. -/
theorem OMA.solution : type_of% @OMA.S_mo_501971.main := by
  refine ⟨?_, ?_⟩
  · intro N R r a hR ha
    exact OMA.P_mo_501971.part1 N R r a hR ha
  · intro M n I vol S H hadd hmul hvol
    exact OMA.P_mo_501971.part2 M n I vol S H hadd hmul hvol
