import OMAReductions.R_Erdos396_erdos_396_R4_H2_R2_H2_R3_H1_R1
import Mathlib

namespace Go1

open Finset

lemma count_le (Q : ℕ) (hQ : 0 < Q) (P : ℕ → Prop) [DecidablePred P] (a M : ℕ) :
    ((range M).filter (fun z => P ((a+z+1) % Q))).card
      ≤ ((range Q).filter P).card * (M/Q+1) := by
  refine le_of_le_of_eq (card_le_card_of_injOn (t := (range Q).filter P ×ˢ range (M/Q+1))
    (fun z => ((a+z+1) % Q, z / Q)) ?_ ?_) (by rw [card_product, card_range])
  · intro z hz
    simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hz
    simp only [coe_product, coe_filter, mem_range, Set.mem_prod, Set.mem_setOf_eq, mem_coe]
    exact ⟨⟨Nat.mod_lt _ hQ, hz.2⟩, Nat.lt_succ_of_le (Nat.div_le_div_right hz.1.le)⟩
  · intro z _ z' _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have e1 : a+z+1 = (a+1)+z := by omega
    have e2 : a+z'+1 = (a+1)+z' := by omega
    rw [e1, e2] at h1
    have h3 : z % Q = z' % Q := Nat.ModEq.add_left_cancel' (a+1) h1
    rw [← Nat.div_add_mod z Q, ← Nat.div_add_mod z' Q, h2, h3]

lemma digit_mod (q k j m : ℕ) (hj : j < k) : (m % q^k) / q^j % q = m / q^j % q := by
  have hk : q^k = q^j * q^(k-j) := by rw [← pow_add]; congr 1; omega
  rw [hk, Nat.mod_mul_right_div_self]
  apply Nat.mod_mod_of_dvd
  exact dvd_pow_self q (by omega)

def NoTop (q k : ℕ) (r : ℕ) : Prop := ∀ j < k, r / q^j % q ≠ q-1

instance (q k : ℕ) : DecidablePred (NoTop q k) := fun r => by unfold NoTop; infer_instance

lemma noTop_card (q : ℕ) (hq : 0 < q) (k : ℕ) :
    ((range (q^k)).filter (NoTop q k)).card ≤ (q-1)^k := by
  induction k with
  | zero => exact (card_filter_le _ _).trans (by simp)
  | succ k ih =>
    calc ((range (q^(k+1))).filter (NoTop q (k+1))).card
        ≤ (((range (q^k)).filter (NoTop q k)) ×ˢ range (q-1)).card := by
          apply card_le_card_of_injOn (fun r => (r % q^k, r / q^k))
          · intro r hr
            simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hr
            simp only [coe_product, coe_filter, mem_range, Set.mem_prod, Set.mem_setOf_eq, mem_coe]
            obtain ⟨hr1, hr2⟩ := hr
            refine ⟨⟨Nat.mod_lt _ (pow_pos hq k), ?_⟩, ?_⟩
            · intro j hj
              rw [digit_mod q k j r hj]
              exact hr2 j (by omega)
            · have h1 : r / q^k < q := Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact hr1)
              have h2 := hr2 k (by omega)
              rw [Nat.mod_eq_of_lt h1] at h2
              omega
          · intro r _ r' _ h
            simp only [Prod.mk.injEq] at h
            rw [← Nat.mod_add_div r (q^k), ← Nat.mod_add_div r' (q^k), h.1, h.2]
      _ = ((range (q^k)).filter (NoTop q k)).card * (q-1) := by rw [card_product, card_range]
      _ ≤ (q-1)^k * (q-1) := Nat.mul_le_mul_right _ ih
      _ = (q-1)^(k+1) := (pow_succ _ _).symm

lemma exists_k (q C : ℕ) (hq : 0 < q) : ∃ k : ℕ, C * (q-1)^k ≤ q^k := by
  have hqR : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq
  have hy : ((q-1 : ℕ) : ℝ) / (q : ℝ) < 1 := by
    rw [div_lt_one hqR]
    exact_mod_cast Nat.sub_lt hq one_pos
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1 / ((C:ℝ)+1) by positivity) hy
  refine ⟨k, ?_⟩
  have hk' : (((q-1:ℕ):ℝ)/(q:ℝ))^k * ((C:ℝ)+1) < 1 := by
    rwa [lt_div_iff₀ (by positivity)] at hk
  rw [div_pow] at hk'
  have hqk : (0:ℝ) < (q:ℝ)^k := by positivity
  have h1 : ((q-1:ℕ):ℝ)^k * ((C:ℝ)+1) < (q:ℝ)^k := by
    have h0 := mul_lt_mul_of_pos_right hk' hqk
    have e : ((q-1:ℕ):ℝ)^k / (q:ℝ)^k * ((C:ℝ)+1) * (q:ℝ)^k = ((q-1:ℕ):ℝ)^k * ((C:ℝ)+1) := by
      field_simp
    linarith
  have h2 : (q-1)^k * (C+1) < q^k := by exact_mod_cast h1
  exact Nat.le_of_lt (lt_of_le_of_lt
    (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)) h2)

lemma key (p : ℕ) (hp : p.Prime) (K L : ℕ) (hL : 0 < L) :
    ∃ h N : ℕ, 0 < h ∧ ∀ a T : ℕ, N ≤ T →
      ∃ E : Finset ℕ, K * E.card ≤ T ∧ ∀ z < L*T, z ∉ E →
        ¬ p^h ∣ (a + z + 1) ∧ ∃ j : ℕ, (a + z + 1) / (p^h)^j % (p^h) = p^h-1 := by
  obtain ⟨h, hh⟩ : ∃ h, h = 4*K*L+1 := ⟨_, rfl⟩
  have hq0 : 4*K*L < p^h :=
    calc 4*K*L < h := by omega
      _ < 2^h := Nat.lt_two_pow_self
      _ ≤ p^h := Nat.pow_le_pow_left hp.two_le h
  obtain ⟨q, hqdef⟩ : ∃ q, q = p^h := ⟨_, rfl⟩
  rw [← hqdef] at hq0
  have hqpos : 0 < q := by omega
  obtain ⟨k, hk⟩ := exists_k q (4*K*L) hqpos
  refine ⟨h, 4*K*(1+(q-1)^k), by omega, ?_⟩
  intro a T hT
  rw [← hqdef]
  refine ⟨(range (L*T)).filter (fun z => (a+z+1) % q = 0) ∪
    (range (L*T)).filter (fun z => NoTop q k ((a+z+1) % q^k)), ?_, ?_⟩
  · have c1 : ((range (L*T)).filter (fun z => (a+z+1) % q = 0)).card ≤ L*T/q + 1 := by
      have h0 := count_le q hqpos (fun r => r = 0) a (L*T)
      have c : ((range q).filter (fun r => r = 0)).card ≤ 1 := by
        apply card_le_one.mpr
        intro x hx y hy
        simp only [mem_filter] at hx hy
        omega
      calc ((range (L*T)).filter (fun z => (a+z+1) % q = 0)).card
          ≤ ((range q).filter (fun r => r = 0)).card * (L*T/q+1) := h0
        _ ≤ 1 * (L*T/q+1) := Nat.mul_le_mul_right _ c
        _ = L*T/q+1 := one_mul _
    have c2 : ((range (L*T)).filter (fun z => NoTop q k ((a+z+1) % q^k))).card
        ≤ (q-1)^k * (L*T/q^k + 1) :=
      (count_le (q^k) (pow_pos hqpos k) (NoTop q k) a (L*T)).trans
        (Nat.mul_le_mul_right _ (noTop_card q hqpos k))
    have cu := card_union_le ((range (L*T)).filter (fun z => (a+z+1) % q = 0))
      ((range (L*T)).filter (fun z => NoTop q k ((a+z+1) % q^k)))
    have m1 : q * (L*T/q) ≤ L*T := Nat.mul_div_le (L*T) q
    have m2 : q^k * (L*T/q^k) ≤ L*T := Nat.mul_div_le (L*T) (q^k)
    generalize (L*T/q) = d1 at *
    generalize (L*T/q^k) = d2 at *
    generalize (q-1)^k = A at *
    have t1 : 4*K*d1 ≤ T := by
      have h0 : L * (4*K*d1) ≤ L * T :=
        calc L*(4*K*d1) = (4*K*L)*d1 := by ring
          _ ≤ q * d1 := Nat.mul_le_mul_right _ hq0.le
          _ ≤ L*T := m1
      exact Nat.le_of_mul_le_mul_left h0 hL
    have t2 : 4*K*(A*d2) ≤ T := by
      have h0 : L * (4*K*(A*d2)) ≤ L*T :=
        calc L*(4*K*(A*d2)) = (4*K*L*A)*d2 := by ring
          _ ≤ q^k * d2 := Nat.mul_le_mul_right _ hk
          _ ≤ L*T := m2
      exact Nat.le_of_mul_le_mul_left h0 hL
    have e := Nat.mul_le_mul_left K (cu.trans (Nat.add_le_add c1 c2))
    have e2 : 4 * (K * (d1 + 1 + A*(d2+1))) = 4*K*d1 + 4*K*(A*d2) + 4*K*(1+A) := by ring
    omega
  · intro z hz hzE
    simp only [mem_union, mem_filter, mem_range, not_or, not_and] at hzE
    obtain ⟨n1, n2⟩ := hzE
    refine ⟨fun hd => n1 hz (Nat.mod_eq_zero_of_dvd hd), ?_⟩
    have n2' := n2 hz
    unfold NoTop at n2'
    simp only [not_forall, not_not] at n2'
    obtain ⟨j, hj, e⟩ := n2'
    exact ⟨j, by rw [← digit_mod q k j _ hj]; exact e⟩

end Go1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R3_H1_R1.H1 := by
  intro p hp K L hL
  exact Go1.key p hp K L hL
