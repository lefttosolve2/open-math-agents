import OMAStatements.S_mo_229050
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Ring.Finset

open OMA.S_mo_229050

namespace OMA_mo_229050_Proof

/-! ### Part 1: Quantum Yang–Baxter Equation for Jimbo's `R`-matrix -/

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨n, hn⟩
  match n with
  | 0 => left; rfl
  | 1 => right; rfl

private lemma fin4_cases (g : Fin 4) : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 := by
  rcases g with ⟨n, hn⟩
  match n with
  | 0 => left; rfl
  | 1 => right; left; rfl
  | 2 => right; right; left; rfl
  | 3 => right; right; right; rfl

private lemma sum_fin2 {M : Type*} [AddCommMonoid M] (f : Fin 2 → M) :
    Finset.univ.sum f = f 0 + f 1 := by
  have h : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [h, Finset.sum_pair (by decide)]

private lemma my_sum_comm {α β M : Type*} [AddCommMonoid M]
    (s : Finset α) (t : Finset β) (f : α → β → M) :
    (s.sum fun a => t.sum fun b => f a b) = (t.sum fun b => s.sum fun a => f a b) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp only [Finset.sum_cons, ih, Finset.sum_add_distrib]

private lemma jimboR_qybe {K : Type*} [CommRing K] (q qinv : K) (hq : q * qinv = 1) :
    satisfiesQYBE (jimboR q qinv) := by
  intro i j k r s t
  have h01 : ((0 : Fin 2) = 1) = False := by decide
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  have h0 : (qinv - q) * (1 - q * qinv) = 0 := by rw [hq, sub_self, mul_zero]
  have hpos : ∀ a b : K, a - b = (qinv - q) * (1 - q * qinv) → a = b := by
    intro a b hab; rw [h0] at hab; exact sub_eq_zero.mp hab
  have hneg : ∀ a b : K, b - a = (qinv - q) * (1 - q * qinv) → a = b := by
    intro a b hab; rw [h0] at hab; exact (sub_eq_zero.mp hab).symm
  rcases fin2_cases i with rfl | rfl <;>
  rcases fin2_cases j with rfl | rfl <;>
  rcases fin2_cases k with rfl | rfl <;>
  rcases fin2_cases r with rfl | rfl <;>
  rcases fin2_cases s with rfl | rfl <;>
  rcases fin2_cases t with rfl | rfl <;>
  simp only [sum_fin2, jimboR, h01, h10,
    true_and, and_true, false_and, and_false, ite_true, ite_false,
    zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one] <;>
  first
  | ring1
  | exact hpos _ _ (by ring1)
  | exact hneg _ _ (by ring1)

/-! ### Part 2: FRT RTT ⇔ Manin `𝒪_q(M₂)`, centrality of `D_q`, and antipode identities -/

private lemma alg_comm {K H : Type*} [CommRing K] [Ring H] [Algebra K H] (c : K) (x : H) :
    x * algebraMap K H c = algebraMap K H c * x :=
  (Algebra.commutes c x).symm

private lemma rtt_iff_manin {K H : Type*} [CommRing K] [Ring H] [Algebra K H]
    (q qinv : K) (hq : q * qinv = 1) (U : Fin 2 → Fin 2 → H) :
    satisfiesRTT (jimboR q qinv) U ↔ satisfiesManinOq q qinv U := by
  set a := U 0 0
  set b := U 0 1
  set c := U 1 0
  set d := U 1 1
  have hq' : qinv * q = 1 := by rw [mul_comm]; exact hq
  have hqH : algebraMap K H q * algebraMap K H qinv = 1 := by
    rw [← map_mul, hq, map_one]
  have hqH' : algebraMap K H qinv * algebraMap K H q = 1 := by
    rw [← map_mul, hq', map_one]
  constructor
  · intro hrtt
    have h0001 := hrtt 0 0 0 1
    have h0100 := hrtt 0 1 0 0
    have h0111 := hrtt 0 1 1 1
    have h1101 := hrtt 1 1 0 1
    have h0101 := hrtt 0 1 0 1
    have h1001 := hrtt 1 0 0 1
    simp only [sum_fin2, jimboR, Fin.isValue, true_and, and_self, ↓reduceIte,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
      false_and, and_false, map_zero, zero_mul, mul_zero, add_zero, zero_add,
      map_one, one_mul, mul_one] at h0001 h0100 h0111 h1101 h0101 h1001
    have hab : a * b = algebraMap K H q * (b * a) := by
      have h := congrArg (algebraMap K H q * ·) h0001
      rw [← mul_assoc, hqH, one_mul] at h
      exact h
    have hac : a * c = algebraMap K H q * (c * a) := by
      have h1 : a * c + (algebraMap K H qinv - algebraMap K H q) * (c * a) =
          algebraMap K H qinv * (c * a) := by
        rw [← map_sub, ← alg_comm qinv (c * a)]
        exact h0100
      have h2 : a * c + algebraMap K H qinv * (c * a) - algebraMap K H q * (c * a) =
          algebraMap K H qinv * (c * a) := by
        rw [sub_mul, ← add_sub_assoc] at h1
        exact h1
      calc a * c
          = (a * c + algebraMap K H qinv * (c * a) - algebraMap K H q * (c * a)) -
              algebraMap K H qinv * (c * a) + algebraMap K H q * (c * a) := by abel
        _ = algebraMap K H qinv * (c * a) - algebraMap K H qinv * (c * a) +
              algebraMap K H q * (c * a) := by rw [h2]
        _ = algebraMap K H q * (c * a) := by abel
    have hbd : b * d = algebraMap K H q * (d * b) := by
      have h1 : b * d + (algebraMap K H qinv - algebraMap K H q) * (d * b) =
          algebraMap K H qinv * (d * b) := by
        rw [← map_sub, ← alg_comm qinv (d * b)]
        exact h0111
      have h2 : b * d + algebraMap K H qinv * (d * b) - algebraMap K H q * (d * b) =
          algebraMap K H qinv * (d * b) := by
        rw [sub_mul, ← add_sub_assoc] at h1
        exact h1
      calc b * d
          = (b * d + algebraMap K H qinv * (d * b) - algebraMap K H q * (d * b)) -
              algebraMap K H qinv * (d * b) + algebraMap K H q * (d * b) := by abel
        _ = algebraMap K H qinv * (d * b) - algebraMap K H qinv * (d * b) +
              algebraMap K H q * (d * b) := by rw [h2]
        _ = algebraMap K H q * (d * b) := by abel
    have hcd : c * d = algebraMap K H q * (d * c) := by
      have h := congrArg (algebraMap K H q * ·) h1101
      rw [← mul_assoc, hqH, one_mul] at h
      exact h
    have hbc : b * c = c * b := h1001.symm
    have had : a * d - d * a = algebraMap K H (q - qinv) * (b * c) := by
      have h1 : a * d + (algebraMap K H qinv - algebraMap K H q) * (c * b) = d * a := by
        rw [← map_sub]
        exact h0101
      rw [← hbc] at h1
      calc a * d - d * a
          = a * d - (a * d + (algebraMap K H qinv - algebraMap K H q) * (b * c)) := by rw [h1]
        _ = (algebraMap K H q - algebraMap K H qinv) * (b * c) := by
            rw [sub_mul, sub_mul]; abel
        _ = algebraMap K H (q - qinv) * (b * c) := by rw [map_sub]
    exact ⟨hab, hac, hbd, hcd, hbc, had⟩
  · rintro ⟨hab, hac, hbd, hcd, hbc, had⟩ i j r s
    have hba : algebraMap K H qinv * (a * b) = b * a := by
      rw [hab, ← mul_assoc, hqH', one_mul]
    have hca : algebraMap K H qinv * (a * c) = c * a := by
      rw [hac, ← mul_assoc, hqH', one_mul]
    have hdb : algebraMap K H qinv * (b * d) = d * b := by
      rw [hbd, ← mul_assoc, hqH', one_mul]
    have hdc : algebraMap K H qinv * (c * d) = d * c := by
      rw [hcd, ← mul_assoc, hqH', one_mul]
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> rcases fin2_cases r with rfl | rfl <;> rcases fin2_cases s with rfl | rfl <;>
      simp only [sum_fin2, jimboR, Fin.isValue, true_and, and_self, ↓reduceIte,
        show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
        false_and, and_false, map_zero, zero_mul, mul_zero, add_zero, zero_add,
        map_one, one_mul, mul_one]
    · -- (0,0,0,0)
      rw [alg_comm]
    · -- (0,0,0,1)
      exact hba
    · -- (0,0,1,0)
      rw [alg_comm, map_sub, sub_mul, hab]; abel
    · -- (0,0,1,1)
      rw [alg_comm]
    · -- (0,1,0,0)
      rw [alg_comm, map_sub, sub_mul, hac]; abel
    · -- (0,1,0,1)
      rw [← hbc, map_sub, sub_mul]
      have h : a * d - d * a = (algebraMap K H q - algebraMap K H qinv) * (b * c) := by
        rw [← map_sub]; exact had
      rw [sub_mul] at h
      calc a * d + (algebraMap K H qinv * (b * c) - algebraMap K H q * (b * c))
          = d * a + ((a * d - d * a) - (algebraMap K H q * (b * c) - algebraMap K H qinv * (b * c))) := by abel
        _ = d * a := by rw [h, sub_self, add_zero]
    · -- (0,1,1,0)
      rw [alg_comm, hbc, add_comm]
    · -- (0,1,1,1)
      rw [alg_comm, map_sub, sub_mul, hbd]; abel
    · -- (1,0,0,0)
      rw [alg_comm, hca]
    · -- (1,0,0,1)
      exact hbc.symm
    · -- (1,0,1,0)
      rw [alg_comm, map_sub, sub_mul]
      have h : a * d - d * a = (algebraMap K H q - algebraMap K H qinv) * (b * c) := by
        rw [← map_sub]; exact had
      rw [sub_mul] at h
      calc d * a
          = a * d - (a * d - d * a) := by abel
        _ = a * d - (algebraMap K H q * (b * c) - algebraMap K H qinv * (b * c)) := by rw [h]
        _ = (algebraMap K H qinv * (b * c) - algebraMap K H q * (b * c)) + a * d := by abel
    · -- (1,0,1,1)
      rw [alg_comm, hdb]
    · -- (1,1,0,0)
      rw [alg_comm]
    · -- (1,1,0,1)
      exact hdc
    · -- (1,1,1,0)
      rw [alg_comm, map_sub, sub_mul, hcd]; abel
    · -- (1,1,1,1)
      rw [alg_comm]

private lemma qDet_central {K H : Type*} [CommRing K] [Ring H] [Algebra K H]
    (q qinv : K) (hq : q * qinv = 1) (U : Fin 2 → Fin 2 → H)
    (hman : satisfiesManinOq q qinv U) (i j : Fin 2) :
    qDet q U * U i j = U i j * qDet q U := by
  rcases hman with ⟨hab, hac, hbd, hcd, hbc, had⟩
  set a := U 0 0
  set b := U 0 1
  set c := U 1 0
  set d := U 1 1
  have hda : d * a = a * d - (algebraMap K H q - algebraMap K H qinv) * (b * c) := by
    rw [← map_sub]
    calc d * a = a * d - (a * d - d * a) := by abel
      _ = a * d - algebraMap K H (q - qinv) * (b * c) := by rw [had]
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
  · -- commutes with a
    have habc : algebraMap K H q * (b * c * a) = algebraMap K H qinv * (a * (b * c)) := by
      have h1 : a * (b * c) = algebraMap K H q * (algebraMap K H q * (b * c * a)) := by
        calc a * (b * c) = (a * b) * c := (mul_assoc _ _ _).symm
          _ = (algebraMap K H q * (b * a)) * c := by rw [hab]
          _ = algebraMap K H q * (b * (a * c)) := by simp only [mul_assoc]
          _ = algebraMap K H q * (b * (algebraMap K H q * (c * a))) := by rw [hac]
          _ = algebraMap K H q * (algebraMap K H q * (b * c * a)) := by
                rw [← mul_assoc b, alg_comm q b]; simp only [mul_assoc]
      have hqH' : algebraMap K H qinv * algebraMap K H q = 1 := by
        rw [← map_mul, mul_comm, hq, map_one]
      rw [h1, ← mul_assoc (algebraMap K H qinv), hqH', one_mul]
    unfold qDet
    calc (a * d - algebraMap K H q * (b * c)) * a
        = a * (d * a) - algebraMap K H q * (b * c * a) := by rw [sub_mul, mul_assoc, mul_assoc]
      _ = a * (a * d - (algebraMap K H q - algebraMap K H qinv) * (b * c)) -
            algebraMap K H qinv * (a * (b * c)) := by rw [hda, habc]
      _ = a * (a * d) - (algebraMap K H q * (a * (b * c)) - algebraMap K H qinv * (a * (b * c))) -
            algebraMap K H qinv * (a * (b * c)) := by
            rw [mul_sub, sub_mul, mul_sub, ← mul_assoc a (algebraMap K H q), alg_comm q a,
              ← mul_assoc a (algebraMap K H qinv), alg_comm qinv a, mul_assoc, mul_assoc]
      _ = a * (a * d) - a * (algebraMap K H q * (b * c)) := by
            rw [← mul_assoc a (algebraMap K H q), alg_comm q a]; simp only [mul_assoc]; abel
      _ = a * (a * d - algebraMap K H q * (b * c)) := by rw [mul_sub]
  · -- commutes with b
    unfold qDet
    calc (a * d - algebraMap K H q * (b * c)) * b
        = a * (d * b) - algebraMap K H q * (b * (c * b)) := by rw [sub_mul, mul_assoc, mul_assoc, mul_assoc]
      _ = a * (d * b) - algebraMap K H q * (b * (b * c)) := by rw [hbc]
      _ = a * (algebraMap K H qinv * (b * d)) - algebraMap K H q * (b * (b * c)) := by
            rw [hbd, ← mul_assoc (algebraMap K H qinv), ← map_mul, mul_comm qinv q, hq, map_one, one_mul]
      _ = algebraMap K H qinv * ((a * b) * d) - b * (algebraMap K H q * (b * c)) := by
            rw [← mul_assoc a, alg_comm qinv a, ← mul_assoc (algebraMap K H q), ← alg_comm q b]; simp only [mul_assoc]
      _ = algebraMap K H qinv * (algebraMap K H q * (b * a) * d) - b * (algebraMap K H q * (b * c)) := by
            rw [hab]
      _ = b * (a * d) - b * (algebraMap K H q * (b * c)) := by
            rw [mul_assoc (algebraMap K H q), ← mul_assoc (algebraMap K H qinv),
              ← map_mul, mul_comm qinv q, hq, map_one, one_mul]; simp only [mul_assoc]
      _ = b * (a * d - algebraMap K H q * (b * c)) := by rw [mul_sub]
  · -- commutes with c
    unfold qDet
    calc (a * d - algebraMap K H q * (b * c)) * c
        = a * (d * c) - algebraMap K H q * (b * c * c) := by rw [sub_mul, mul_assoc, mul_assoc]
      _ = a * (algebraMap K H qinv * (c * d)) - algebraMap K H q * (c * (b * c)) := by
            rw [hcd, ← mul_assoc (algebraMap K H qinv), ← map_mul, mul_comm qinv q, hq, map_one, one_mul,
              hbc, mul_assoc, ← hbc]
      _ = algebraMap K H qinv * ((a * c) * d) - c * (algebraMap K H q * (b * c)) := by
            rw [← mul_assoc a, alg_comm qinv a, ← mul_assoc (algebraMap K H q), ← alg_comm q c]; simp only [mul_assoc]
      _ = algebraMap K H qinv * (algebraMap K H q * (c * a) * d) - c * (algebraMap K H q * (b * c)) := by
            rw [hac]
      _ = c * (a * d) - c * (algebraMap K H q * (b * c)) := by
            rw [mul_assoc (algebraMap K H q), ← mul_assoc (algebraMap K H qinv),
              ← map_mul, mul_comm qinv q, hq, map_one, one_mul]; simp only [mul_assoc]
      _ = c * (a * d - algebraMap K H q * (b * c)) := by rw [mul_sub]
  · -- commutes with d
    have hbcd : algebraMap K H q * (d * (b * c)) = algebraMap K H qinv * (b * c * d) := by
      have h1 : b * c * d = algebraMap K H q * (algebraMap K H q * (d * (b * c))) := by
        calc b * c * d = b * (c * d) := mul_assoc _ _ _
          _ = b * (algebraMap K H q * (d * c)) := by rw [hcd]
          _ = algebraMap K H q * ((b * d) * c) := by rw [← mul_assoc b, alg_comm q b]; simp only [mul_assoc]
          _ = algebraMap K H q * ((algebraMap K H q * (d * b)) * c) := by rw [hbd]
          _ = algebraMap K H q * (algebraMap K H q * (d * (b * c))) := by simp only [mul_assoc]
      have hqH' : algebraMap K H qinv * algebraMap K H q = 1 := by
        rw [← map_mul, mul_comm, hq, map_one]
      rw [h1, ← mul_assoc (algebraMap K H qinv), hqH', one_mul]
    unfold qDet
    symm
    calc d * (a * d - algebraMap K H q * (b * c))
        = (d * a) * d - algebraMap K H q * (d * (b * c)) := by
            rw [mul_sub, ← mul_assoc d a d, ← mul_assoc d (algebraMap K H q), alg_comm q d, mul_assoc, mul_assoc]
      _ = (a * d - (algebraMap K H q - algebraMap K H qinv) * (b * c)) * d -
            algebraMap K H qinv * (b * c * d) := by rw [hda, hbcd]
      _ = (a * d) * d - (algebraMap K H q * (b * c * d) - algebraMap K H qinv * (b * c * d)) -
            algebraMap K H qinv * (b * c * d) := by
            rw [sub_mul, sub_mul, sub_mul]; simp only [mul_assoc]
      _ = (a * d) * d - algebraMap K H q * (b * c) * d := by simp only [mul_assoc]; abel
      _ = (a * d - algebraMap K H q * (b * c)) * d := by rw [sub_mul]

private lemma qDet_antipode {K H : Type*} [CommRing K] [Ring H] [Algebra K H]
    (q qinv : K) (hq : q * qinv = 1) (U : Fin 2 → Fin 2 → H)
    (hman : satisfiesManinOq q qinv U) (hdet : qDet q U = 1) :
    let SU : Fin 2 → Fin 2 → H := fun i j =>
      if i = 0 ∧ j = 0 then U 1 1
      else if i = 0 ∧ j = 1 then algebraMap K H (-qinv) * U 0 1
      else if i = 1 ∧ j = 0 then algebraMap K H (-q) * U 1 0
      else U 0 0
    (∀ i j, Finset.univ.sum (fun k => SU i k * U k j) = if i = j then 1 else 0) ∧
    (∀ i j, Finset.univ.sum (fun k => U i k * SU k j) = if i = j then 1 else 0) := by
  rcases hman with ⟨hab, hac, hbd, hcd, hbc, had⟩
  set a := U 0 0
  set b := U 0 1
  set c := U 1 0
  set d := U 1 1
  have hqH : algebraMap K H q * algebraMap K H qinv = 1 := by rw [← map_mul, hq, map_one]
  have hqH' : algebraMap K H qinv * algebraMap K H q = 1 := by
    rw [← map_mul, mul_comm, hq, map_one]
  have hda : d * a - algebraMap K H qinv * (b * c) = 1 := by
    have h1 : a * d - algebraMap K H q * (b * c) = 1 := hdet
    have h2 : a * d - d * a = (algebraMap K H q - algebraMap K H qinv) * (b * c) := by
      rw [← map_sub]; exact had
    rw [sub_mul] at h2
    calc d * a - algebraMap K H qinv * (b * c)
        = (a * d - algebraMap K H q * (b * c)) -
            ((a * d - d * a) - (algebraMap K H q * (b * c) - algebraMap K H qinv * (b * c))) := by abel
      _ = 1 := by rw [h1, h2, sub_self, sub_zero]
  have h01 : ((0 : Fin 2) = 1) = False := by decide
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  constructor
  · intro i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp only [sum_fin2, h01, h10, and_self, false_and, and_false,
        ite_true, ite_false, map_neg, neg_mul]
    · rw [mul_assoc, ← sub_eq_add_neg]; exact hda
    · rw [mul_assoc, hbd, ← mul_assoc, hqH', one_mul, add_neg_cancel]
    · rw [mul_assoc, ← hac, neg_add_cancel]
    · rw [mul_assoc, ← hbc, neg_add_eq_sub]; exact hdet
  · intro i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp only [sum_fin2, h01, h10, and_self, false_and, and_false,
        ite_true, ite_false, map_neg, neg_mul, mul_neg]
    · rw [← mul_assoc b, alg_comm q b, mul_assoc, ← sub_eq_add_neg]; exact hdet
    · rw [← mul_assoc a, alg_comm qinv a, mul_assoc, hab, ← mul_assoc, hqH', one_mul,
        neg_add_cancel]
    · rw [← mul_assoc d, alg_comm q d, mul_assoc, ← hcd, add_neg_cancel]
    · rw [← mul_assoc c, alg_comm qinv c, mul_assoc, ← hbc, neg_add_eq_sub]; exact hda

/-! ### Part 3: General Maschke cosemisimplicity theorem via normalized right Haar functional -/

private lemma maschke_cosemisimple {K H : Type*} [CommRing K] [Ring H] [Algebra K H] {d : ℕ}
    (U : Fin d → Fin d → H) (S : H → H) (h : H → K)
    (hcorep : isMatrixCorepWithAntipode (K := K) U S)
    (hhaar : isNormalizedRightHaarOn U S h)
    (P : Fin d → Fin d → K) (hP : isInvariantProj U P) :
    ∃ Q : Fin d → Fin d → K, isIntertwinerProj U P Q := by
  rcases hcorep with ⟨hSadd, hSsmul, hSU, hUS⟩
  rcases hhaar with ⟨hhadd, hhsmul, hh1, hrinv⟩
  rcases hP with ⟨hP2, hUP⟩
  have hS0 : S 0 = 0 := by
    have := hSsmul 0 0; simpa using this
  have hSsum : ∀ (s : Finset (Fin d)) (f : Fin d → H),
      S (s.sum f) = s.sum (fun i => S (f i)) := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simpa using hS0
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, hSadd, ih]
  have hh0 : h 0 = 0 := by
    have := hhsmul 0 0; simpa using this
  have hhsum : ∀ (s : Finset (Fin d)) (f : Fin d → H),
      h (s.sum f) = s.sum (fun i => h (f i)) := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simpa using hh0
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, hhadd, ih]
  -- Applying K-linear S entrywise to U * P = P * U * P gives S(U) * P = P * S(U) * P!
  have hSUP : ∀ i j,
      Finset.univ.sum (fun k => S (U i k) * algebraMap K H (P k j)) =
      Finset.univ.sum (fun r => Finset.univ.sum (fun s =>
        algebraMap K H (P i r) * S (U r s) * algebraMap K H (P s j))) := by
    intro i j
    have h1 := congrArg S (hUP i j)
    rw [hSsum, hSsum] at h1
    have hlhs : Finset.univ.sum (fun k => S (U i k * algebraMap K H (P k j))) =
        Finset.univ.sum (fun k => S (U i k) * algebraMap K H (P k j)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [alg_comm, hSsmul, ← alg_comm]
    have hrhs : Finset.univ.sum (fun r => S (Finset.univ.sum fun s =>
          algebraMap K H (P i r) * U r s * algebraMap K H (P s j))) =
        Finset.univ.sum (fun r => Finset.univ.sum fun s =>
          algebraMap K H (P i r) * S (U r s) * algebraMap K H (P s j)) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hSsum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [alg_comm (P s j), ← mul_assoc, ← map_mul, hSsmul, map_mul, mul_assoc, ← alg_comm (P s j)]
    rw [← hlhs, ← hrhs]
    exact h1
  -- Define the Haar-averaged projection Q_{ij} = ∑ r s, P_{rs} * h (S(U_{ir}) * U_{sj})
  let Q : Fin d → Fin d → K := fun i j =>
    Finset.univ.sum fun r => Finset.univ.sum fun s => P r s * h (S (U i r) * U s j)
  have hQP : ∀ i j, Finset.univ.sum (fun k => Q i k * P k j) = P i j := by
    intro i j
    have hstep : Finset.univ.sum (fun k => Q i k * P k j) =
        h (Finset.univ.sum fun r => Finset.univ.sum fun s =>
          algebraMap K H (P r s) * (S (U i r) *
            Finset.univ.sum fun k => U s k * algebraMap K H (P k j))) := by
      rw [hhsum]
      simp_rw [Q, hhsum, hhsmul, Finset.sum_mul]
      rw [my_sum_comm _ _ _]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [my_sum_comm _ _ _]
      refine Finset.sum_congr rfl fun s _ => ?_
      have h1 : Finset.univ.sum (fun k => P r s * h (S (U i r) * U s k) * P k j) =
          P r s * h (Finset.univ.sum fun k => algebraMap K H (P k j) * (S (U i r) * U s k)) := by
        rw [hhsum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [hhsmul]; ring
      rw [h1]
      congr 2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by
        rw [← mul_assoc, ← alg_comm (P k j) (S (U i r)), mul_assoc, ← alg_comm (P k j) (U s k)]
    rw [hstep]
    -- Use U * P = P * U * P, then P² = P, then S(U) * U = I!
    have hinner : (Finset.univ.sum fun r => Finset.univ.sum fun s =>
        algebraMap K H (P r s) * (S (U i r) *
          Finset.univ.sum fun k => U s k * algebraMap K H (P k j))) =
        algebraMap K H (P i j) := by
      simp_rw [hUP]
      calc (Finset.univ.sum fun r => Finset.univ.sum fun s =>
              algebraMap K H (P r s) * (S (U i r) *
                Finset.univ.sum fun t => Finset.univ.sum fun w =>
                  algebraMap K H (P s t) * U t w * algebraMap K H (P w j)))
          = Finset.univ.sum fun r => Finset.univ.sum fun t => Finset.univ.sum fun w =>
              (Finset.univ.sum fun s => algebraMap K H (P r s) * algebraMap K H (P s t)) *
              (S (U i r) * U t w * algebraMap K H (P w j)) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [my_sum_comm _ _ _]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [my_sum_comm _ _ _]
            refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun s _ => by
              rw [← mul_assoc (S (U i r)), ← mul_assoc (S (U i r)), alg_comm (P s t) (S (U i r))]
              simp only [mul_assoc]
        _ = Finset.univ.sum fun r => Finset.univ.sum fun t => Finset.univ.sum fun w =>
              algebraMap K H (P r t) * (S (U i r) * U t w * algebraMap K H (P w j)) := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ =>
              Finset.sum_congr rfl fun w _ => ?_
            have hp : (Finset.univ.sum fun s => algebraMap K H (P r s) * algebraMap K H (P s t)) =
                algebraMap K H (P r t) := by
              simp_rw [← map_mul]
              rw [← map_sum, hP2 r t]
            rw [hp]
        _ = Finset.univ.sum fun r => Finset.univ.sum fun w =>
              S (U i r) * (Finset.univ.sum fun t => algebraMap K H (P r t) * U t w * algebraMap K H (P w j)) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [my_sum_comm _ _ _]
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => by
              rw [← mul_assoc (algebraMap K H (P r t)), ← mul_assoc (algebraMap K H (P r t)),
                ← alg_comm (P r t) (S (U i r))]; simp only [mul_assoc]
        _ = Finset.univ.sum fun r =>
              S (U i r) * (Finset.univ.sum fun k => U r k * algebraMap K H (P k j)) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [← Finset.mul_sum]; congr 1; rw [my_sum_comm _ _ _, ← hUP r j]
        _ = Finset.univ.sum fun k =>
              (Finset.univ.sum fun r => S (U i r) * U r k) * algebraMap K H (P k j) := by
            simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            exact my_sum_comm _ _ _
        _ = Finset.univ.sum fun k => (if i = k then (1 : H) else 0) * algebraMap K H (P k j) := by
            refine Finset.sum_congr rfl fun k _ => by rw [hSU i k]
        _ = algebraMap K H (P i j) := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro k _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
    rw [hinner, ← mul_one (algebraMap K H (P i j)), hhsmul, hh1, mul_one]
  have hPQ : ∀ i j, Finset.univ.sum (fun k => P i k * Q k j) = Q i j := by
    intro i j
    have hstep : Finset.univ.sum (fun k => P i k * Q k j) =
        h (Finset.univ.sum fun r => Finset.univ.sum fun s =>
          algebraMap K H (P r s) *
            ((Finset.univ.sum fun k => algebraMap K H (P i k) * S (U k r)) * U s j)) := by
      rw [hhsum]
      simp_rw [Q, hhsum, hhsmul, Finset.mul_sum]
      calc Finset.univ.sum (fun k => Finset.univ.sum (fun r => Finset.univ.sum (fun s =>
              P i k * (P r s * h (S (U k r) * U s j)))))
          = Finset.univ.sum (fun r => Finset.univ.sum (fun s => Finset.univ.sum (fun k =>
              P r s * (P i k * h (S (U k r) * U s j))))) := by
            rw [my_sum_comm _ _ _]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [my_sum_comm _ _ _]
            refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k _ => by ring
        _ = Finset.univ.sum (fun r => Finset.univ.sum (fun s =>
              P r s * h ((Finset.univ.sum fun k => algebraMap K H (P i k) * S (U k r)) * U s j))) := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.sum_mul, hhsum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by rw [mul_assoc, hhsmul]
    rw [hstep]
    have hinner : (Finset.univ.sum fun r => Finset.univ.sum fun s =>
        algebraMap K H (P r s) *
          ((Finset.univ.sum fun k => algebraMap K H (P i k) * S (U k r)) * U s j)) =
        Finset.univ.sum fun r => Finset.univ.sum fun s =>
          algebraMap K H (P r s) * (S (U i r) * U s j) := by
      -- Since S(U) * P = P * S(U) * P, we have P * S(U) * P = S(U) * P!
      calc (Finset.univ.sum fun r => Finset.univ.sum fun s =>
              algebraMap K H (P r s) *
                ((Finset.univ.sum fun k => algebraMap K H (P i k) * S (U k r)) * U s j))
          = Finset.univ.sum fun s =>
              (Finset.univ.sum fun k => Finset.univ.sum fun r =>
                algebraMap K H (P i k) * S (U k r) * algebraMap K H (P r s)) * U s j := by
            rw [my_sum_comm _ _ _]
            refine Finset.sum_congr rfl fun s _ => ?_
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [my_sum_comm _ _ _]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => by
              rw [alg_comm (P r s) (algebraMap K H (P i k) * S (U k r))]
              simp only [mul_assoc]
        _ = Finset.univ.sum fun s =>
              (Finset.univ.sum fun r => S (U i r) * algebraMap K H (P r s)) * U s j := by
            refine Finset.sum_congr rfl fun s _ => by rw [← hSUP i s]
        _ = Finset.univ.sum fun r => Finset.univ.sum fun s =>
              algebraMap K H (P r s) * (S (U i r) * U s j) := by
            simp_rw [Finset.sum_mul]
            rw [my_sum_comm _ _ _]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
            rw [alg_comm (P r s) (S (U i r)), mul_assoc]
    rw [hinner, hhsum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hhsum]
    refine Finset.sum_congr rfl fun s _ => hhsmul _ _
  have hQ2 : ∀ i j, Finset.univ.sum (fun k => Q i k * Q k j) = Q i j := by
    intro i j
    calc Finset.univ.sum (fun k => Q i k * Q k j)
        = Finset.univ.sum (fun k => Q i k * Finset.univ.sum (fun r => P k r * Q r j)) := by
          refine Finset.sum_congr rfl fun k _ => by rw [hPQ k j]
      _ = Finset.univ.sum (fun r => (Finset.univ.sum fun k => Q i k * P k r) * Q r j) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact my_sum_comm _ _ _
      _ = Finset.univ.sum (fun r => P i r * Q r j) := by
          refine Finset.sum_congr rfl fun r _ => by rw [hQP i r]
      _ = Q i j := hPQ i j
  have hUQ : ∀ i j,
      Finset.univ.sum (fun k => U i k * algebraMap K H (Q k j)) =
      Finset.univ.sum (fun k => algebraMap K H (Q i k) * U k j) := by
    intro i j
    -- Key identity: for fixed r, s, j:
    -- ∑ k, U_{ik} * h(S(U_{kr}) U_{sj}) = ∑ b, h(S(U_{ir}) U_{sb}) * U_{bj}
    have hkey : ∀ r s,
        Finset.univ.sum (fun k => U i k * algebraMap K H (h (S (U k r) * U s j))) =
        Finset.univ.sum (fun b => algebraMap K H (h (S (U i r) * U s b)) * U b j) := by
      intro r s
      calc Finset.univ.sum (fun k => U i k * algebraMap K H (h (S (U k r) * U s j)))
          = Finset.univ.sum (fun k => U i k *
              Finset.univ.sum (fun a => Finset.univ.sum fun b =>
                algebraMap K H (h (S (U a r) * U s b)) * (S (U k a) * U b j))) := by
            refine Finset.sum_congr rfl fun k _ => by rw [hrinv k r s j]
        _ = Finset.univ.sum fun a => Finset.univ.sum fun b =>
              algebraMap K H (h (S (U a r) * U s b)) *
                ((Finset.univ.sum fun k => U i k * S (U k a)) * U b j) := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [my_sum_comm _ _ _]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [my_sum_comm _ _ _]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by
              rw [← mul_assoc (U i k), alg_comm (h (S (U a r) * U s b)) (U i k)]
              simp only [mul_assoc]
        _ = Finset.univ.sum fun a => Finset.univ.sum fun b =>
              algebraMap K H (h (S (U a r) * U s b)) * ((if i = a then (1 : H) else 0) * U b j) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hUS i a]
        _ = Finset.univ.sum fun b => algebraMap K H (h (S (U i r) * U s b)) * U b j := by
            rw [my_sum_comm _ _ _]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_eq_single i]
            · simp
            · intro a _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
    calc Finset.univ.sum (fun k => U i k * algebraMap K H (Q k j))
        = Finset.univ.sum fun r => Finset.univ.sum fun s =>
            algebraMap K H (P r s) *
              Finset.univ.sum (fun k => U i k * algebraMap K H (h (S (U k r) * U s j))) := by
          simp_rw [Q, map_sum, map_mul, Finset.mul_sum]
          rw [my_sum_comm _ _ _]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [my_sum_comm _ _ _]
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k _ => by
            rw [← mul_assoc (U i k), alg_comm (P r s) (U i k), mul_assoc]
      _ = Finset.univ.sum fun r => Finset.univ.sum fun s =>
            algebraMap K H (P r s) *
              Finset.univ.sum (fun b => algebraMap K H (h (S (U i r) * U s b)) * U b j) := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by rw [hkey r s]
      _ = Finset.univ.sum (fun b => algebraMap K H (Q i b) * U b j) := by
          simp_rw [Q, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
          calc Finset.univ.sum (fun r => Finset.univ.sum fun s => Finset.univ.sum fun b =>
                  algebraMap K H (P r s) * (algebraMap K H (h (S (U i r) * U s b)) * U b j))
              = Finset.univ.sum fun r => Finset.univ.sum fun b => Finset.univ.sum fun s =>
                  algebraMap K H (P r s) * (algebraMap K H (h (S (U i r) * U s b)) * U b j) := by
                refine Finset.sum_congr rfl fun r _ => my_sum_comm _ _ _
            _ = Finset.univ.sum fun b => Finset.univ.sum fun r => Finset.univ.sum fun s =>
                  algebraMap K H (P r s) * algebraMap K H (h (S (U i r) * U s b)) * U b j := by
                rw [my_sum_comm _ _ _]
                refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r _ =>
                  Finset.sum_congr rfl fun s _ => (mul_assoc _ _ _).symm
  exact ⟨Q, hQ2, hQP, hPQ, hUQ⟩

/-! ### Part 4: Concrete cosemisimple FRT Hopf algebra `Fun(C₄, ℚ)` at `q = 1` -/

private lemma c4_cosemisimple_frt :
    (∀ i j : Fin 2, U_C4 i j ≠ 0) ∧
    satisfiesRTT (jimboR (1 : ℚ) 1) U_C4 ∧
    qDet (1 : ℚ) U_C4 = 1 ∧
    isMatrixCorepWithAntipode (K := ℚ) U_C4 S_C4 ∧
    isNormalizedRightHaarOn U_C4 S_C4 haar_C4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j h
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · have := congrFun h 0; norm_num [U_C4] at this
    · have := congrFun h 1; norm_num [U_C4] at this
    · have := congrFun h 1; norm_num [U_C4] at this
    · have := congrFun h 0; norm_num [U_C4] at this
  · refine (rtt_iff_manin (1 : ℚ) 1 (by norm_num) U_C4).mpr ?_
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext g <;>
      simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, Pi.zero_apply, map_one, one_mul, sub_self, map_zero, zero_mul] <;> ring
  · funext g
    rcases fin4_cases g with rfl | rfl | rfl | rfl <;>
      simp [qDet, U_C4]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y; funext g; rfl
    · intro c x; funext g; rfl
    · intro i j; funext g
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        rcases fin4_cases g with rfl | rfl | rfl | rfl <;>
        simp [sum_fin2, U_C4, S_C4]
    · intro i j; funext g
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        rcases fin4_cases g with rfl | rfl | rfl | rfl <;>
        simp [sum_fin2, U_C4, S_C4]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y; simp only [haar_C4, Pi.add_apply]; ring
    · intro c x; simp only [haar_C4, Pi.mul_apply, Algebra.algebraMap_eq_smul_one,
        Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]; ring
    · norm_num [haar_C4]
    · -- Translation invariance of haar_C4 + group representation property of U_C4!
      have hU_mul : ∀ (i j : Fin 2) (x y : Fin 4),
          U_C4 i 0 x * U_C4 0 j y + U_C4 i 1 x * U_C4 1 j y = U_C4 i j (x + y) := by
        intro i j x y
        rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
          rcases fin4_cases x with rfl | rfl | rfl | rfl <;>
          rcases fin4_cases y with rfl | rfl | rfl | rfl <;>
          simp [U_C4]
      have hSU_eq : ∀ (i j : Fin 2) (x : Fin 4), S_C4 (U_C4 i j) x = U_C4 i j (-x) := by
        have hn0 : -(0 : Fin 4) = 0 := rfl
        have hn1 : -(1 : Fin 4) = 3 := rfl
        have hn2 : -(2 : Fin 4) = 2 := rfl
        have hn3 : -(3 : Fin 4) = 1 := rfl
        intro i j x
        rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
          rcases fin4_cases x with rfl | rfl | rfl | rfl <;>
          simp only [hn0, hn1, hn2, hn3] <;> simp [U_C4, S_C4]
      have hshift : ∀ (f : Fin 4 → ℚ) (g : Fin 4),
          haar_C4 (fun x => f (x + g)) = haar_C4 f := by
        intro f g
        rcases fin4_cases g with rfl | rfl | rfl | rfl
        · change (f 0 + f 1 + f 2 + f 3) / 4 = (f 0 + f 1 + f 2 + f 3) / 4; rfl
        · change (f 1 + f 2 + f 3 + f 0) / 4 = (f 0 + f 1 + f 2 + f 3) / 4; ring
        · change (f 2 + f 3 + f 0 + f 1) / 4 = (f 0 + f 1 + f 2 + f 3) / 4; ring
        · change (f 3 + f 0 + f 1 + f 2) / 4 = (f 0 + f 1 + f 2 + f 3) / 4; ring
      intro i r s j
      funext g
      have hfn : ∀ a b, S_C4 (U_C4 a r) * U_C4 s b = fun x => U_C4 a r (-x) * U_C4 s b x :=
        fun a b => funext fun x => by simp [Pi.mul_apply, hSU_eq]
      simp only [sum_fin2, Pi.add_apply, Pi.mul_apply, Algebra.algebraMap_eq_smul_one,
        Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one, hSU_eq, hfn]
      have hexp :
          haar_C4 (fun x => U_C4 0 r (-x) * U_C4 s 0 x) * (U_C4 i 0 (-g) * U_C4 0 j g) +
          haar_C4 (fun x => U_C4 0 r (-x) * U_C4 s 1 x) * (U_C4 i 0 (-g) * U_C4 1 j g) +
          (haar_C4 (fun x => U_C4 1 r (-x) * U_C4 s 0 x) * (U_C4 i 1 (-g) * U_C4 0 j g) +
          haar_C4 (fun x => U_C4 1 r (-x) * U_C4 s 1 x) * (U_C4 i 1 (-g) * U_C4 1 j g)) =
          haar_C4 (fun x =>
            (U_C4 i 0 (-g) * U_C4 0 r (-x) + U_C4 i 1 (-g) * U_C4 1 r (-x)) *
            (U_C4 s 0 x * U_C4 0 j g + U_C4 s 1 x * U_C4 1 j g)) := by
        simp only [haar_C4]; ring
      rw [hexp]
      have harg : (fun x : Fin 4 =>
            (U_C4 i 0 (-g) * U_C4 0 r (-x) + U_C4 i 1 (-g) * U_C4 1 r (-x)) *
            (U_C4 s 0 x * U_C4 0 j g + U_C4 s 1 x * U_C4 1 j g)) =
          (fun x : Fin 4 => U_C4 i r (-(x + g)) * U_C4 s j (x + g)) := by
        funext x
        rw [hU_mul i r (-g) (-x), hU_mul s j x g, (show ∀ a b : Fin 4, -a + -b = -(b + a) by decide) g x]
      rw [harg]
      exact hshift (fun x => U_C4 i r (-x) * U_C4 s j x) g

/-! ### Part 5a: General root-of-unity Haar obstruction at `[2]_q = q + q⁻¹ = 0` -/

private lemma root_of_unity_haar_obstruction {K H : Type*} [CommRing K] [Ring H] [Algebra K H]
    (q qinv : K) (hq : q * qinv = 1) (U : Fin 2 → Fin 2 → H) (h : H → K)
    (hrtt : satisfiesRTT (jimboR q qinv) U) (hdet : qDet q U = 1)
    (hhadd : ∀ x y, h (x + y) = h x + h y)
    (hhsmul : ∀ c x, h (algebraMap K H c * x) = c * h x)
    (hh1 : h 1 = 1)
    (hrinv_bc :
      algebraMap K H (h (U 0 0 * U 1 0)) * (U 0 1 * U 0 0) +
      algebraMap K H (h (U 0 0 * U 1 1)) * (U 0 1 * U 1 0) +
      algebraMap K H (h (U 0 1 * U 1 0)) * (U 1 1 * U 0 0) +
      algebraMap K H (h (U 0 1 * U 1 1)) * (U 1 1 * U 1 0) =
      algebraMap K H (h (U 0 1 * U 1 0)))
    (hli : ∀ c0 c1 c2 c3 : K,
      algebraMap K H c0 + algebraMap K H c1 * (U 0 1 * U 0 0) +
        algebraMap K H c2 * (U 0 1 * U 1 0) +
        algebraMap K H c3 * (U 1 1 * U 1 0) = 0 →
      c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0) :
    (q + qinv) * h (U 0 1 * U 1 0) = -1 := by
  have hman := (rtt_iff_manin q qinv hq U).mp hrtt
  have had_eq : U 0 0 * U 1 1 = 1 + algebraMap K H q * (U 0 1 * U 1 0) := by
    have h1 : U 0 0 * U 1 1 - algebraMap K H q * (U 0 1 * U 1 0) = 1 := hdet
    calc U 0 0 * U 1 1
        = (U 0 0 * U 1 1 - algebraMap K H q * (U 0 1 * U 1 0)) +
            algebraMap K H q * (U 0 1 * U 1 0) := by abel
      _ = 1 + algebraMap K H q * (U 0 1 * U 1 0) := by rw [h1]
  have hda_eq : U 1 1 * U 0 0 = 1 + algebraMap K H qinv * (U 0 1 * U 1 0) := by
    have h2 : U 0 0 * U 1 1 - U 1 1 * U 0 0 =
        (algebraMap K H q - algebraMap K H qinv) * (U 0 1 * U 1 0) := by
      rw [← map_sub]; exact hman.2.2.2.2.2
    rw [sub_mul] at h2
    calc U 1 1 * U 0 0
        = U 0 0 * U 1 1 - (U 0 0 * U 1 1 - U 1 1 * U 0 0) := by abel
      _ = (1 + algebraMap K H q * (U 0 1 * U 1 0)) -
            (algebraMap K H q * (U 0 1 * U 1 0) - algebraMap K H qinv * (U 0 1 * U 1 0)) := by
          rw [h2, had_eq]
      _ = 1 + algebraMap K H qinv * (U 0 1 * U 1 0) := by abel
  have hhad : h (U 0 0 * U 1 1) = 1 + q * h (U 0 1 * U 1 0) := by
    rw [had_eq, hhadd, hh1, hhsmul]
  have hlin :
      algebraMap K H 0 +
      algebraMap K H (h (U 0 0 * U 1 0)) * (U 0 1 * U 0 0) +
      algebraMap K H (h (U 0 0 * U 1 1) + h (U 0 1 * U 1 0) * qinv) * (U 0 1 * U 1 0) +
      algebraMap K H (h (U 0 1 * U 1 1)) * (U 1 1 * U 1 0) = 0 := by
    rw [hda_eq, mul_add, mul_one, ← mul_assoc (algebraMap K H (h (U 0 1 * U 1 0))), ← map_mul] at hrinv_bc
    rw [map_zero, zero_add, map_add, add_mul]
    calc algebraMap K H (h (U 0 0 * U 1 0)) * (U 0 1 * U 0 0) +
          (algebraMap K H (h (U 0 0 * U 1 1)) * (U 0 1 * U 1 0) +
            algebraMap K H (h (U 0 1 * U 1 0) * qinv) * (U 0 1 * U 1 0)) +
          algebraMap K H (h (U 0 1 * U 1 1)) * (U 1 1 * U 1 0)
        = (algebraMap K H (h (U 0 0 * U 1 0)) * (U 0 1 * U 0 0) +
            algebraMap K H (h (U 0 0 * U 1 1)) * (U 0 1 * U 1 0) +
            (algebraMap K H (h (U 0 1 * U 1 0)) +
              algebraMap K H (h (U 0 1 * U 1 0) * qinv) * (U 0 1 * U 1 0)) +
            algebraMap K H (h (U 0 1 * U 1 1)) * (U 1 1 * U 1 0)) -
            algebraMap K H (h (U 0 1 * U 1 0)) := by abel
      _ = algebraMap K H (h (U 0 1 * U 1 0)) - algebraMap K H (h (U 0 1 * U 1 0)) := by
          rw [hrinv_bc]
      _ = 0 := sub_self _
  have hc2 := (hli _ _ _ _ hlin).2.2.1
  rw [hhad] at hc2
  have : 1 + (q + qinv) * h (U 0 1 * U 1 0) = 0 := by
    calc 1 + (q + qinv) * h (U 0 1 * U 1 0)
        = 1 + q * h (U 0 1 * U 1 0) + h (U 0 1 * U 1 0) * qinv := by ring
      _ = 0 := hc2
  calc (q + qinv) * h (U 0 1 * U 1 0)
      = (1 + (q + qinv) * h (U 0 1 * U 1 0)) - 1 := by ring
    _ = 0 - 1 := by rw [this]
    _ = -1 := by ring

/-! ### Part 5b: Concrete 16-dimensional non-cosemisimple FRT Hopf algebra `H₁₆ = 𝒪_i(SL₂)/(a⁴-1,b²,c²,d⁴-1)` -/

private lemma qiMul_assoc (x y z : ℚ × ℚ) : qiMul (qiMul x y) z = qiMul x (qiMul y z) := by
  ext <;> simp only [qiMul] <;> ring

private lemma qiMul_add_left (x y z : ℚ × ℚ) : qiMul (x + y) z = qiMul x z + qiMul y z := by
  ext <;> simp only [qiMul, Prod.fst_add, Prod.snd_add] <;> ring

private lemma qiMul_add_right (x y z : ℚ × ℚ) : qiMul x (y + z) = qiMul x y + qiMul x z := by
  ext <;> simp only [qiMul, Prod.fst_add, Prod.snd_add] <;> ring

private lemma qiMul_zero_left (y : ℚ × ℚ) : qiMul (0, 0) y = (0, 0) := by
  ext <;> simp [qiMul]

private lemma qiMul_zero_right (x : ℚ × ℚ) : qiMul x (0, 0) = (0, 0) := by
  ext <;> simp [qiMul]

private lemma qiMul_one_left (y : ℚ × ℚ) : qiMul (1, 0) y = y := by
  ext <;> simp [qiMul]

private lemma qiMul_one_right (x : ℚ × ℚ) : qiMul x (1, 0) = x := by
  ext <;> simp [qiMul]

private lemma qiMul_sum_left {ι : Type*} (s : Finset ι) (f : ι → ℚ × ℚ) (z : ℚ × ℚ) :
    qiMul (s.sum f) z = s.sum (fun i => qiMul (f i) z) := by
  induction s using Finset.cons_induction with
  | empty => exact qiMul_zero_left z
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, qiMul_add_left, ih]

private lemma qiMul_sum_right {ι : Type*} (x : ℚ × ℚ) (s : Finset ι) (f : ι → ℚ × ℚ) :
    qiMul x (s.sum f) = s.sum (fun i => qiMul x (f i)) := by
  induction s using Finset.cons_induction with
  | empty => exact qiMul_zero_right x
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, qiMul_add_right, ih]

private lemma negIPow_add (a b : ℕ) : negIPow (a + b) = qiMul (negIPow a) (negIPow b) := by
  have ha : a % 4 < 4 := Nat.mod_lt a (by decide)
  have hb : b % 4 < 4 := Nat.mod_lt b (by decide)
  have hab : (a + b) % 4 = (a % 4 + b % 4) % 4 := Nat.add_mod a b 4
  simp only [negIPow, hab]
  have hmod : ∀ n : ℕ, n < 4 → n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hmod (a % 4) ha with h1 | h1 | h1 | h1 <;>
  rcases hmod (b % 4) hb with h2 | h2 | h2 | h2 <;>
  simp only [h1, h2, qiMul] <;> norm_num

private lemma mod4_pack (r s t : ℕ) (hr : r < 4) : (r + 4 * s + 8 * t) % 4 = r := by omega
private lemma div4_mod2_pack (r s t : ℕ) (hr : r < 4) (hs : s < 2) :
    (r + 4 * s + 8 * t) / 4 % 2 = s := by omega
private lemma div8_pack (r s t : ℕ) (hr : r < 4) (hs : s < 2) :
    (r + 4 * s + 8 * t) / 8 = t := by omega

private lemma mulBasis16_eq_zero (u v : Fin 16)
    (h : (u.1 / 4) % 2 + (v.1 / 4) % 2 ≥ 2 ∨ u.1 / 8 + v.1 / 8 ≥ 2) :
    mulBasis16 u v = (⟨0, by decide⟩, (0, 0)) := by
  unfold mulBasis16; exact dif_pos h

private lemma mulBasis16_eq_pos (u v : Fin 16)
    (h : ¬ ((u.1 / 4) % 2 + (v.1 / 4) % 2 ≥ 2 ∨ u.1 / 8 + v.1 / 8 ≥ 2)) :
    mulBasis16 u v =
      (⟨(u.1 % 4 + v.1 % 4) % 4 + 4 * ((u.1 / 4) % 2 + (v.1 / 4) % 2) + 8 * (u.1 / 8 + v.1 / 8),
        by have := u.2; have := v.2; omega⟩,
       negIPow ((v.1 % 4) * ((u.1 / 4) % 2 + u.1 / 8))) := by
  unfold mulBasis16; exact dif_neg h

private lemma add_mod4_assoc (a b c : ℕ) :
    ((a + b) % 4 + c) % 4 = (a + (b + c) % 4) % 4 :=
  calc ((a + b) % 4 + c) % 4
      = ((a + b) % 4 % 4 + c % 4) % 4 := Nat.add_mod _ _ _
    _ = ((a + b) % 4 + c % 4) % 4 := by rw [Nat.mod_mod]
    _ = (a + b + c) % 4 := (Nat.add_mod _ _ _).symm
    _ = (a + (b + c)) % 4 := by rw [add_assoc]
    _ = (a % 4 + (b + c) % 4) % 4 := Nat.add_mod _ _ _
    _ = (a % 4 + (b + c) % 4 % 4) % 4 := by rw [Nat.mod_mod]
    _ = (a + (b + c) % 4) % 4 := (Nat.add_mod _ _ _).symm

private lemma mulBasis16_assoc (u v w : Fin 16) :
    let p1 := mulBasis16 u v
    let p2 := mulBasis16 p1.1 w
    let q1 := mulBasis16 v w
    let q2 := mulBasis16 u q1.1
    (qiMul p1.2 p2.2 = (0, 0) ∧ qiMul q1.2 q2.2 = (0, 0)) ∨
    (p2.1 = q2.1 ∧ qiMul p1.2 p2.2 = qiMul q1.2 q2.2) := by
  dsimp only
  set r1 := u.1 % 4; set s1 := (u.1 / 4) % 2; set t1 := u.1 / 8
  set r2 := v.1 % 4; set s2 := (v.1 / 4) % 2; set t2 := v.1 / 8
  set r3 := w.1 % 4; set s3 := (w.1 / 4) % 2; set t3 := w.1 / 8
  by_cases h12 : s1 + s2 ≥ 2 ∨ t1 + t2 ≥ 2
  · rw [mulBasis16_eq_zero u v h12]
    left
    refine ⟨qiMul_zero_left _, ?_⟩
    by_cases h23 : s2 + s3 ≥ 2 ∨ t2 + t3 ≥ 2
    · rw [mulBasis16_eq_zero v w h23]; exact qiMul_zero_left _
    · rw [mulBasis16_eq_pos v w h23]
      have hs23 : s2 + s3 < 2 := Nat.lt_of_not_le (fun h => h23 (Or.inl h))
      have h123 : s1 + ((r2 + r3) % 4 + 4 * (s2 + s3) + 8 * (t2 + t3)) / 4 % 2 ≥ 2 ∨
          t1 + ((r2 + r3) % 4 + 4 * (s2 + s3) + 8 * (t2 + t3)) / 8 ≥ 2 := by
        rw [div4_mod2_pack _ _ _ (Nat.mod_lt _ (by decide)) hs23,
            div8_pack _ _ _ (Nat.mod_lt _ (by decide)) hs23]
        exact h12.imp
          (fun h => Nat.le_trans h (Nat.add_le_add_left (Nat.le_add_right s2 s3) s1))
          (fun h => Nat.le_trans h (Nat.add_le_add_left (Nat.le_add_right t2 t3) t1))
      rw [mulBasis16_eq_zero _ _ h123]; exact qiMul_zero_right _
  · rw [mulBasis16_eq_pos u v h12]
    have hs12 : s1 + s2 < 2 := Nat.lt_of_not_le (fun h => h12 (Or.inl h))
    have hL_s : ((r1 + r2) % 4 + 4 * (s1 + s2) + 8 * (t1 + t2)) / 4 % 2 = s1 + s2 :=
      div4_mod2_pack _ _ _ (Nat.mod_lt _ (by decide)) hs12
    have hL_t : ((r1 + r2) % 4 + 4 * (s1 + s2) + 8 * (t1 + t2)) / 8 = t1 + t2 :=
      div8_pack _ _ _ (Nat.mod_lt _ (by decide)) hs12
    have hL_r : ((r1 + r2) % 4 + 4 * (s1 + s2) + 8 * (t1 + t2)) % 4 = (r1 + r2) % 4 :=
      mod4_pack _ _ _ (Nat.mod_lt _ (by decide))
    by_cases h23 : s2 + s3 ≥ 2 ∨ t2 + t3 ≥ 2
    · rw [mulBasis16_eq_zero v w h23]
      left
      have h123 : ((r1 + r2) % 4 + 4 * (s1 + s2) + 8 * (t1 + t2)) / 4 % 2 + s3 ≥ 2 ∨
          ((r1 + r2) % 4 + 4 * (s1 + s2) + 8 * (t1 + t2)) / 8 + t3 ≥ 2 := by
        rw [hL_s, hL_t, add_assoc, add_assoc]
        exact h23.imp
          (fun h => Nat.le_trans h (Nat.le_add_left _ _))
          (fun h => Nat.le_trans h (Nat.le_add_left _ _))
      rw [mulBasis16_eq_zero _ _ h123]
      exact ⟨qiMul_zero_right _, qiMul_zero_left _⟩
    · rw [mulBasis16_eq_pos v w h23]
      have hs23 : s2 + s3 < 2 := Nat.lt_of_not_le (fun h => h23 (Or.inl h))
      have hR_s : ((r2 + r3) % 4 + 4 * (s2 + s3) + 8 * (t2 + t3)) / 4 % 2 = s2 + s3 :=
        div4_mod2_pack _ _ _ (Nat.mod_lt _ (by decide)) hs23
      have hR_t : ((r2 + r3) % 4 + 4 * (s2 + s3) + 8 * (t2 + t3)) / 8 = t2 + t3 :=
        div8_pack _ _ _ (Nat.mod_lt _ (by decide)) hs23
      have hR_r : ((r2 + r3) % 4 + 4 * (s2 + s3) + 8 * (t2 + t3)) % 4 = (r2 + r3) % 4 :=
        mod4_pack _ _ _ (Nat.mod_lt _ (by decide))
      by_cases h123 : s1 + s2 + s3 ≥ 2 ∨ t1 + t2 + t3 ≥ 2
      · have hL : ((r1 + r2) % 4 + 4 * (s1 + s2) + 8 * (t1 + t2)) / 4 % 2 + s3 ≥ 2 ∨
            ((r1 + r2) % 4 + 4 * (s1 + s2) + 8 * (t1 + t2)) / 8 + t3 ≥ 2 := by
          rw [hL_s, hL_t]; exact h123
        have hR : s1 + ((r2 + r3) % 4 + 4 * (s2 + s3) + 8 * (t2 + t3)) / 4 % 2 ≥ 2 ∨
            t1 + ((r2 + r3) % 4 + 4 * (s2 + s3) + 8 * (t2 + t3)) / 8 ≥ 2 := by
          rw [hR_s, hR_t, ← add_assoc, ← add_assoc]; exact h123
        rw [mulBasis16_eq_zero _ _ hL, mulBasis16_eq_zero _ _ hR]
        left; exact ⟨qiMul_zero_right _, qiMul_zero_right _⟩
      · have hL : ¬ (((r1 + r2) % 4 + 4 * (s1 + s2) + 8 * (t1 + t2)) / 4 % 2 + s3 ≥ 2 ∨
            ((r1 + r2) % 4 + 4 * (s1 + s2) + 8 * (t1 + t2)) / 8 + t3 ≥ 2) := by
          rw [hL_s, hL_t]; exact h123
        have hR : ¬ (s1 + ((r2 + r3) % 4 + 4 * (s2 + s3) + 8 * (t2 + t3)) / 4 % 2 ≥ 2 ∨
            t1 + ((r2 + r3) % 4 + 4 * (s2 + s3) + 8 * (t2 + t3)) / 8 ≥ 2) := by
          rw [hR_s, hR_t, ← add_assoc, ← add_assoc]; exact h123
        rw [mulBasis16_eq_pos _ _ hL, mulBasis16_eq_pos _ _ hR]
        right
        constructor
        · apply Fin.ext; dsimp only; rw [hL_r, hL_s, hL_t, hR_r, hR_s, hR_t, add_mod4_assoc]; ring
        · dsimp only
          rw [← negIPow_add, ← negIPow_add]
          have hmod :
              (r2 * (s1 + t1) +
                r3 * (((r1 + r2) % 4 + 4 * (s1 + s2) + 8 * (t1 + t2)) / 4 % 2 +
                  ((r1 + r2) % 4 + 4 * (s1 + s2) + 8 * (t1 + t2)) / 8)) % 4 =
              (r3 * (s2 + t2) +
                ((r2 + r3) % 4 + 4 * (s2 + s3) + 8 * (t2 + t3)) % 4 * (s1 + t1)) % 4 := by
            rw [hL_s, hL_t, hR_r]
            have h1 : r2 * (s1 + t1) + r3 * (s1 + s2 + (t1 + t2)) =
                r3 * (s2 + t2) + (r2 + r3) * (s1 + t1) := by ring
            rw [h1, Nat.add_mod, Nat.add_mod (r3 * (s2 + t2)), Nat.mul_mod (r2 + r3) (s1 + t1) 4,
              Nat.mul_mod ((r2 + r3) % 4) (s1 + t1) 4, Nat.mod_mod]
          unfold negIPow; rw [hmod]

private lemma mul16_assoc (x y z : Fin 16 → ℚ × ℚ) :
    mul16 (mul16 x y) z = mul16 x (mul16 y z) := by
  funext t
  unfold mul16
  have hlhs : (Finset.univ.sum fun u : Fin 16 => Finset.univ.sum fun w : Fin 16 =>
      if (mulBasis16 u w).1 = t then
        qiMul (qiMul (Finset.univ.sum fun a : Fin 16 => Finset.univ.sum fun b : Fin 16 =>
          if (mulBasis16 a b).1 = u then qiMul (qiMul (x a) (y b)) (mulBasis16 a b).2 else (0, 0))
          (z w)) (mulBasis16 u w).2
      else (0, 0)) =
    Finset.univ.sum fun a : Fin 16 => Finset.univ.sum fun b : Fin 16 => Finset.univ.sum fun w : Fin 16 =>
      if (mulBasis16 (mulBasis16 a b).1 w).1 = t then
        qiMul (qiMul (qiMul (x a) (y b)) (z w))
          (qiMul (mulBasis16 a b).2 (mulBasis16 (mulBasis16 a b).1 w).2)
      else (0, 0) := by
    have h1 : ∀ u w : Fin 16,
        (if (mulBasis16 u w).1 = t then
          qiMul (qiMul (Finset.univ.sum fun a : Fin 16 => Finset.univ.sum fun b : Fin 16 =>
            if (mulBasis16 a b).1 = u then qiMul (qiMul (x a) (y b)) (mulBasis16 a b).2 else (0, 0))
            (z w)) (mulBasis16 u w).2
        else (0, 0)) =
        Finset.univ.sum fun a : Fin 16 => Finset.univ.sum fun b : Fin 16 =>
          if (mulBasis16 a b).1 = u ∧ (mulBasis16 u w).1 = t then
            qiMul (qiMul (qiMul (x a) (y b)) (z w))
              (qiMul (mulBasis16 a b).2 (mulBasis16 u w).2)
          else (0, 0) := by
      intro u w
      by_cases hwt : (mulBasis16 u w).1 = t
      · rw [if_pos hwt, qiMul_sum_left, qiMul_sum_left]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [qiMul_sum_left, qiMul_sum_left]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hab : (mulBasis16 a b).1 = u
        · rw [if_pos hab, if_pos ⟨hab, hwt⟩]
          ext <;> simp only [qiMul] <;> ring
        · rw [if_neg hab, if_neg (fun h => hab h.1), qiMul_zero_left, qiMul_zero_left]
      · rw [if_neg hwt]
        symm
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        rw [if_neg (fun h => hwt h.2)]; rfl
    simp_rw [h1]
    rw [my_sum_comm _ _ _]
    calc Finset.univ.sum (fun w => Finset.univ.sum fun u => Finset.univ.sum fun a => Finset.univ.sum fun b =>
            if (mulBasis16 a b).1 = u ∧ (mulBasis16 u w).1 = t then
              qiMul (qiMul (qiMul (x a) (y b)) (z w)) (qiMul (mulBasis16 a b).2 (mulBasis16 u w).2)
            else (0, 0))
        = Finset.univ.sum fun a => Finset.univ.sum fun b => Finset.univ.sum fun w =>
            Finset.univ.sum fun u =>
              if (mulBasis16 a b).1 = u ∧ (mulBasis16 u w).1 = t then
                qiMul (qiMul (qiMul (x a) (y b)) (z w)) (qiMul (mulBasis16 a b).2 (mulBasis16 u w).2)
              else (0, 0) := by
          -- swap w, u, a, b cleanly
          have hswap : ∀ (F : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℚ × ℚ),
              (Finset.univ.sum fun w => Finset.univ.sum fun u => Finset.univ.sum fun a => Finset.univ.sum fun b => F w u a b) =
              (Finset.univ.sum fun a => Finset.univ.sum fun b => Finset.univ.sum fun w => Finset.univ.sum fun u => F w u a b) := by
            intro F
            calc (Finset.univ.sum fun w => Finset.univ.sum fun u => Finset.univ.sum fun a => Finset.univ.sum fun b => F w u a b)
                = Finset.univ.sum fun w => Finset.univ.sum fun a => Finset.univ.sum fun u => Finset.univ.sum fun b => F w u a b := by
                  refine Finset.sum_congr rfl fun w _ => my_sum_comm _ _ _
              _ = Finset.univ.sum fun a => Finset.univ.sum fun w => Finset.univ.sum fun u => Finset.univ.sum fun b => F w u a b := my_sum_comm _ _ _
              _ = Finset.univ.sum fun a => Finset.univ.sum fun w => Finset.univ.sum fun b => Finset.univ.sum fun u => F w u a b := by
                  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun w _ => my_sum_comm _ _ _
              _ = Finset.univ.sum fun a => Finset.univ.sum fun b => Finset.univ.sum fun w => Finset.univ.sum fun u => F w u a b := by
                  refine Finset.sum_congr rfl fun a _ => my_sum_comm _ _ _
          exact hswap _
      _ = Finset.univ.sum fun a => Finset.univ.sum fun b => Finset.univ.sum fun w =>
            if (mulBasis16 (mulBasis16 a b).1 w).1 = t then
              qiMul (qiMul (qiMul (x a) (y b)) (z w))
                (qiMul (mulBasis16 a b).2 (mulBasis16 (mulBasis16 a b).1 w).2)
            else (0, 0) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_eq_single (mulBasis16 a b).1]
          · by_cases h : (mulBasis16 (mulBasis16 a b).1 w).1 = t
            · rw [if_pos ⟨rfl, h⟩, if_pos h]
            · rw [if_neg (fun hh => h hh.2), if_neg h]
          · intro u _ hne; rw [if_neg (fun hh => hne hh.1.symm)]; rfl
          · intro h; exact absurd (Finset.mem_univ _) h
  have hrhs : (Finset.univ.sum fun a : Fin 16 => Finset.univ.sum fun u : Fin 16 =>
      if (mulBasis16 a u).1 = t then
        qiMul (qiMul (x a) (Finset.univ.sum fun b : Fin 16 => Finset.univ.sum fun w : Fin 16 =>
          if (mulBasis16 b w).1 = u then qiMul (qiMul (y b) (z w)) (mulBasis16 b w).2 else (0, 0)))
          (mulBasis16 a u).2
      else (0, 0)) =
    Finset.univ.sum fun a : Fin 16 => Finset.univ.sum fun b : Fin 16 => Finset.univ.sum fun w : Fin 16 =>
      if (mulBasis16 a (mulBasis16 b w).1).1 = t then
        qiMul (qiMul (qiMul (x a) (y b)) (z w))
          (qiMul (mulBasis16 b w).2 (mulBasis16 a (mulBasis16 b w).1).2)
      else (0, 0) := by
    have h1 : ∀ a u : Fin 16,
        (if (mulBasis16 a u).1 = t then
          qiMul (qiMul (x a) (Finset.univ.sum fun b : Fin 16 => Finset.univ.sum fun w : Fin 16 =>
            if (mulBasis16 b w).1 = u then qiMul (qiMul (y b) (z w)) (mulBasis16 b w).2 else (0, 0)))
            (mulBasis16 a u).2
        else (0, 0)) =
        Finset.univ.sum fun b : Fin 16 => Finset.univ.sum fun w : Fin 16 =>
          if (mulBasis16 b w).1 = u ∧ (mulBasis16 a u).1 = t then
            qiMul (qiMul (qiMul (x a) (y b)) (z w))
              (qiMul (mulBasis16 b w).2 (mulBasis16 a u).2)
          else (0, 0) := by
      intro a u
      by_cases hat : (mulBasis16 a u).1 = t
      · rw [if_pos hat, qiMul_sum_right, qiMul_sum_left]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [qiMul_sum_right, qiMul_sum_left]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hbw : (mulBasis16 b w).1 = u
        · rw [if_pos hbw, if_pos ⟨hbw, hat⟩]
          ext <;> simp only [qiMul] <;> ring
        · rw [if_neg hbw, if_neg (fun h => hbw h.1), qiMul_zero_right, qiMul_zero_left]
      · rw [if_neg hat]
        symm
        refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun w _ => ?_
        rw [if_neg (fun h => hat h.2)]; rfl
    simp_rw [h1]
    refine Finset.sum_congr rfl fun a _ => ?_
    calc Finset.univ.sum (fun u => Finset.univ.sum fun b => Finset.univ.sum fun w =>
            if (mulBasis16 b w).1 = u ∧ (mulBasis16 a u).1 = t then
              qiMul (qiMul (qiMul (x a) (y b)) (z w)) (qiMul (mulBasis16 b w).2 (mulBasis16 a u).2)
            else (0, 0))
        = Finset.univ.sum fun b => Finset.univ.sum fun w => Finset.univ.sum fun u =>
            if (mulBasis16 b w).1 = u ∧ (mulBasis16 a u).1 = t then
              qiMul (qiMul (qiMul (x a) (y b)) (z w)) (qiMul (mulBasis16 b w).2 (mulBasis16 a u).2)
            else (0, 0) := by
          rw [my_sum_comm _ _ _]
          refine Finset.sum_congr rfl fun b _ => my_sum_comm _ _ _
      _ = Finset.univ.sum fun b => Finset.univ.sum fun w =>
            if (mulBasis16 a (mulBasis16 b w).1).1 = t then
              qiMul (qiMul (qiMul (x a) (y b)) (z w))
                (qiMul (mulBasis16 b w).2 (mulBasis16 a (mulBasis16 b w).1).2)
            else (0, 0) := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_eq_single (mulBasis16 b w).1]
          · by_cases h : (mulBasis16 a (mulBasis16 b w).1).1 = t
            · rw [if_pos ⟨rfl, h⟩, if_pos h]
            · rw [if_neg (fun hh => h hh.2), if_neg h]
          · intro u _ hne; rw [if_neg (fun hh => hne hh.1.symm)]; rfl
          · intro h; exact absurd (Finset.mem_univ _) h
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun w _ => ?_
  rcases mulBasis16_assoc a b w with ⟨hz1, hz2⟩ | ⟨hidx, hval⟩
  · rw [hz1, hz2, qiMul_zero_right]; split_ifs <;> rfl
  · rw [hidx, hval]

private lemma mulBasis16_zero_left (t : Fin 16) : mulBasis16 0 t = (t, (1, 0)) := by
  have h : ¬ (((0 : Fin 16).1 / 4) % 2 + (t.1 / 4) % 2 ≥ 2 ∨ (0 : Fin 16).1 / 8 + t.1 / 8 ≥ 2) := by
    have := t.2; omega
  rw [mulBasis16_eq_pos 0 t h]
  refine Prod.ext (Fin.ext ?_) ?_
  · dsimp only; have := t.2; omega
  · simp [negIPow]

private lemma mulBasis16_zero_right (t : Fin 16) : mulBasis16 t 0 = (t, (1, 0)) := by
  have h : ¬ ((t.1 / 4) % 2 + ((0 : Fin 16).1 / 4) % 2 ≥ 2 ∨ t.1 / 8 + (0 : Fin 16).1 / 8 ≥ 2) := by
    have := t.2; omega
  rw [mulBasis16_eq_pos t 0 h]
  refine Prod.ext (Fin.ext ?_) ?_
  · dsimp only; have := t.2; omega
  · simp [negIPow]

private lemma mul16_one (x : Fin 16 → ℚ × ℚ) :
    mul16 one16 x = x ∧ mul16 x one16 = x := by
  constructor
  · funext t
    unfold mul16
    rw [Finset.sum_eq_single (0 : Fin 16)]
    · rw [Finset.sum_eq_single t]
      · rw [mulBasis16_zero_left t]; simp [one16, qiMul_one_left, qiMul_one_right]
      · intro v _ hne; rw [mulBasis16_zero_left v, if_neg hne]; rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro u _ hne
      refine Finset.sum_eq_zero fun v _ => ?_
      have hu : one16 u = (0, 0) := by
        simp only [one16]; exact if_neg (fun h0 => hne (Fin.ext h0))
      dsimp only; rw [hu, qiMul_zero_left, qiMul_zero_left]
      split_ifs <;> rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  · funext t
    unfold mul16
    rw [Finset.sum_eq_single t]
    · rw [Finset.sum_eq_single (0 : Fin 16)]
      · rw [mulBasis16_zero_right t]; simp [one16, qiMul_one_right]
      · intro v _ hne
        have hv : one16 v = (0, 0) := by
          simp only [one16]; exact if_neg (fun h0 => hne (Fin.ext h0))
        dsimp only; rw [hv, qiMul_zero_right, qiMul_zero_left]
        split_ifs <;> rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro u _ hne
      rw [Finset.sum_eq_single (0 : Fin 16)]
      · rw [mulBasis16_zero_right u, if_neg hne]; rfl
      · intro v _ hne'
        have hv : one16 v = (0, 0) := by
          simp only [one16]; exact if_neg (fun h0 => hne' (Fin.ext h0))
        dsimp only; rw [hv, qiMul_zero_right, qiMul_zero_left]
        split_ifs <;> rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h

private def e16 (k : Fin 16) : Fin 16 → ℚ × ℚ :=
  fun w => if w = k then (1, 0) else (0, 0)

private lemma mul16_e16 (u v : Fin 16) :
    mul16 (e16 u) (e16 v) = smul16 (mulBasis16 u v).2 (e16 (mulBasis16 u v).1) := by
  funext w
  unfold mul16 smul16 e16
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single v]
    · simp only [↓reduceIte, qiMul_one_left]
      by_cases hw : (mulBasis16 u v).1 = w
      · rw [if_pos hw, if_pos hw.symm, qiMul_one_right]
      · rw [if_neg hw, if_neg (fun h => hw h.symm), qiMul_zero_right]
    · intro b _ hne
      simp only [if_neg hne, qiMul_zero_right, qiMul_zero_left]
      split_ifs <;> rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ hne
    refine Finset.sum_eq_zero fun b _ => ?_
    simp only [if_neg hne, qiMul_zero_left]
    split_ifs <;> rfl
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma mul16_add_left (x y z : Fin 16 → ℚ × ℚ) :
    mul16 (x + y) z = mul16 x z + mul16 y z := by
  funext w
  simp only [mul16, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · rw [qiMul_add_left, qiMul_add_left]
  · simp

private lemma mul16_add_right (x y z : Fin 16 → ℚ × ℚ) :
    mul16 x (y + z) = mul16 x y + mul16 x z := by
  funext w
  simp only [mul16, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · rw [qiMul_add_right, qiMul_add_left]
  · simp

private lemma mul16_smul_left (c : ℚ × ℚ) (x y : Fin 16 → ℚ × ℚ) :
    mul16 (smul16 c x) y = smul16 c (mul16 x y) := by
  funext w
  simp only [mul16, smul16, qiMul_sum_right]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · exact Prod.ext (by simp only [qiMul]; ring) (by simp only [qiMul]; ring)
  · rw [qiMul_zero_right]

private lemma mul16_smul_right (c : ℚ × ℚ) (x y : Fin 16 → ℚ × ℚ) :
    mul16 x (smul16 c y) = smul16 c (mul16 x y) := by
  funext w
  simp only [mul16, smul16, qiMul_sum_right]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · exact Prod.ext (by simp only [qiMul]; ring) (by simp only [qiMul]; ring)
  · rw [qiMul_zero_right]

private lemma smul16_smul (c d : ℚ × ℚ) (x : Fin 16 → ℚ × ℚ) :
    smul16 c (smul16 d x) = smul16 (qiMul c d) x := by
  funext w; exact (qiMul_assoc c d (x w)).symm

private lemma smul16_one (x : Fin 16 → ℚ × ℚ) : smul16 (1, 0) x = x := by
  funext w; exact qiMul_one_left (x w)

private lemma smul16_zero (x : Fin 16 → ℚ × ℚ) : smul16 (0, 0) x = 0 := by
  funext w; exact qiMul_zero_left (x w)

private lemma h16_frt_and_no_haar :
    mul16 (U16 0 0) (U16 0 1) = smul16 (0, 1) (mul16 (U16 0 1) (U16 0 0)) ∧
    mul16 (U16 0 0) (U16 1 0) = smul16 (0, 1) (mul16 (U16 1 0) (U16 0 0)) ∧
    mul16 (U16 0 1) (U16 1 1) = smul16 (0, 1) (mul16 (U16 1 1) (U16 0 1)) ∧
    mul16 (U16 1 0) (U16 1 1) = smul16 (0, 1) (mul16 (U16 1 1) (U16 1 0)) ∧
    mul16 (U16 0 1) (U16 1 0) = mul16 (U16 1 0) (U16 0 1) ∧
    mul16 (U16 0 0) (U16 1 1) - mul16 (U16 1 1) (U16 0 0) =
      smul16 (0, 2) (mul16 (U16 0 1) (U16 1 0)) ∧
    mul16 (U16 0 0) (U16 1 1) - smul16 (0, 1) (mul16 (U16 0 1) (U16 1 0)) = one16 ∧
    (∀ i j : Fin 2,
      (Finset.univ.sum fun k : Fin 2 => mul16 (SU16 i k) (U16 k j)) =
        if i = j then one16 else 0) ∧
    (∀ i j : Fin 2,
      (Finset.univ.sum fun k : Fin 2 => mul16 (U16 i k) (SU16 k j)) =
        if i = j then one16 else 0) ∧
    (¬ ∃ h : (Fin 16 → ℚ × ℚ) → ℚ × ℚ,
      (∀ x y, h (x + y) = h x + h y) ∧
      (∀ c x, h (smul16 c x) = qiMul c (h x)) ∧
      h one16 = (1, 0) ∧
      smul16 (h (mul16 (U16 0 0) (U16 1 0))) (mul16 (U16 0 1) (U16 0 0)) +
        smul16 (h (mul16 (U16 0 0) (U16 1 1))) (mul16 (U16 0 1) (U16 1 0)) +
        smul16 (h (mul16 (U16 0 1) (U16 1 0))) (mul16 (U16 1 1) (U16 0 0)) +
        smul16 (h (mul16 (U16 0 1) (U16 1 1))) (mul16 (U16 1 1) (U16 1 0)) =
        smul16 (h (mul16 (U16 0 1) (U16 1 0))) one16) := by
  have hone : one16 = e16 0 := by
    funext w; unfold one16 e16; by_cases h : w.1 = 0 <;> simp [h, Fin.ext_iff]
  have ha : U16 0 0 = e16 1 := by
    funext w; unfold U16 e16; by_cases h : w.1 = 1 <;> simp [h, Fin.ext_iff]
  have hb : U16 0 1 = e16 4 := by
    funext w; unfold U16 e16; by_cases h : w.1 = 4 <;> simp [h, Fin.ext_iff]
  have hc : U16 1 0 = e16 8 := by
    funext w; unfold U16 e16; by_cases h : w.1 = 8 <;> simp [h, Fin.ext_iff]
  have hd : U16 1 1 = e16 3 + smul16 (0, 1) (e16 15) := by
    funext w; unfold U16 e16 smul16
    by_cases h3 : w = 3
    · subst h3; simp [qiMul]
    · by_cases h15 : w = 15
      · subst h15; simp [qiMul]
      · have h3' : w.1 ≠ 3 := fun h => h3 (Fin.ext h)
        have h15' : w.1 ≠ 15 := fun h => h15 (Fin.ext h)
        simp [h3, h15, h3', h15', qiMul]
  have hab : mul16 (U16 0 0) (U16 0 1) = e16 5 := by
    rw [ha, hb, mul16_e16, show mulBasis16 1 4 = (5, (1, 0)) by simp [mulBasis16, negIPow], smul16_one]
  have hba : mul16 (U16 0 1) (U16 0 0) = smul16 (0, -1) (e16 5) := by
    rw [ha, hb, mul16_e16, show mulBasis16 4 1 = (5, (0, -1)) by simp [mulBasis16, negIPow]]
  have hac : mul16 (U16 0 0) (U16 1 0) = e16 9 := by
    rw [ha, hc, mul16_e16, show mulBasis16 1 8 = (9, (1, 0)) by simp [mulBasis16, negIPow], smul16_one]
  have hca : mul16 (U16 1 0) (U16 0 0) = smul16 (0, -1) (e16 9) := by
    rw [ha, hc, mul16_e16, show mulBasis16 8 1 = (9, (0, -1)) by simp [mulBasis16, negIPow]]
  have hbc : mul16 (U16 0 1) (U16 1 0) = e16 12 := by
    rw [hb, hc, mul16_e16, show mulBasis16 4 8 = (12, (1, 0)) by simp [mulBasis16, negIPow], smul16_one]
  have hcb : mul16 (U16 1 0) (U16 0 1) = e16 12 := by
    rw [hb, hc, mul16_e16, show mulBasis16 8 4 = (12, (1, 0)) by simp [mulBasis16, negIPow], smul16_one]
  have hbd : mul16 (U16 0 1) (U16 1 1) = smul16 (0, 1) (e16 7) := by
    rw [hb, hd, mul16_add_right, mul16_smul_right, mul16_e16, mul16_e16,
      show mulBasis16 4 3 = (7, (0, 1)) by simp [mulBasis16, negIPow],
      show mulBasis16 4 15 = (0, (0, 0)) by simp [mulBasis16],
      smul16_smul, show qiMul (0, 1) (0, 0) = (0, 0) by simp [qiMul], smul16_zero, add_zero]
  have hdb : mul16 (U16 1 1) (U16 0 1) = e16 7 := by
    rw [hb, hd, mul16_add_left, mul16_smul_left, mul16_e16, mul16_e16,
      show mulBasis16 3 4 = (7, (1, 0)) by simp [mulBasis16, negIPow],
      show mulBasis16 15 4 = (0, (0, 0)) by simp [mulBasis16],
      smul16_one, smul16_smul, show qiMul (0, 1) (0, 0) = (0, 0) by simp [qiMul], smul16_zero, add_zero]
  have hcd : mul16 (U16 1 0) (U16 1 1) = smul16 (0, 1) (e16 11) := by
    rw [hc, hd, mul16_add_right, mul16_smul_right, mul16_e16, mul16_e16,
      show mulBasis16 8 3 = (11, (0, 1)) by simp [mulBasis16, negIPow],
      show mulBasis16 8 15 = (0, (0, 0)) by simp [mulBasis16],
      smul16_smul, show qiMul (0, 1) (0, 0) = (0, 0) by simp [qiMul], smul16_zero, add_zero]
  have hdc : mul16 (U16 1 1) (U16 1 0) = e16 11 := by
    rw [hc, hd, mul16_add_left, mul16_smul_left, mul16_e16, mul16_e16,
      show mulBasis16 3 8 = (11, (1, 0)) by simp [mulBasis16, negIPow],
      show mulBasis16 15 8 = (0, (0, 0)) by simp [mulBasis16],
      smul16_one, smul16_smul, show qiMul (0, 1) (0, 0) = (0, 0) by simp [qiMul], smul16_zero, add_zero]
  have had : mul16 (U16 0 0) (U16 1 1) = e16 0 + smul16 (0, 1) (e16 12) := by
    rw [ha, hd, mul16_add_right, mul16_smul_right, mul16_e16, mul16_e16,
      show mulBasis16 1 3 = (0, (1, 0)) by simp [mulBasis16, negIPow],
      show mulBasis16 1 15 = (12, (1, 0)) by simp [mulBasis16, negIPow],
      smul16_one, smul16_one]
  have hda : mul16 (U16 1 1) (U16 0 0) = e16 0 + smul16 (0, -1) (e16 12) := by
    rw [ha, hd, mul16_add_left, mul16_smul_left, mul16_e16, mul16_e16,
      show mulBasis16 3 1 = (0, (1, 0)) by simp [mulBasis16, negIPow],
      show mulBasis16 15 1 = (12, (-1, 0)) by simp [mulBasis16, negIPow],
      smul16_one, smul16_smul, show qiMul (0, 1) (-1, 0) = (0, -1) by simp [qiMul]]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hab, hba, smul16_smul, show qiMul (0, 1) (0, -1) = (1, 0) by simp [qiMul], smul16_one]
  · rw [hac, hca, smul16_smul, show qiMul (0, 1) (0, -1) = (1, 0) by simp [qiMul], smul16_one]
  · rw [hbd, hdb]
  · rw [hcd, hdc]
  · rw [hbc, hcb]
  · rw [had, hda, hbc]
    funext w; ext <;> simp only [Pi.sub_apply, Pi.add_apply, smul16, qiMul,
      Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] <;> ring
  · rw [had, hbc, hone]; abel
  · intro i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp only [sum_fin2, SU16, true_and, ↓reduceIte,
        show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, false_and,
        mul16_smul_left]
    · rw [hda, hbc, hone]
      funext w; ext <;> simp only [Pi.add_apply, smul16, qiMul, Prod.fst_add, Prod.snd_add] <;> ring
    · rw [hdb, hbd, smul16_smul, show qiMul (0, 1) (0, 1) = (-1, 0) by simp [qiMul]]
      funext w; ext <;> simp only [Pi.add_apply, Pi.zero_apply, smul16, qiMul,
        Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] <;> ring
    · rw [hca, hac, smul16_smul, show qiMul (0, -1) (0, -1) = (-1, 0) by simp [qiMul]]
      funext w; ext <;> simp only [Pi.add_apply, Pi.zero_apply, smul16, qiMul,
        Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] <;> ring
    · rw [hcb, had, hone]
      funext w; ext <;> simp only [Pi.add_apply, smul16, qiMul, Prod.fst_add, Prod.snd_add] <;> ring
  · intro i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp only [sum_fin2, SU16, and_self, ↓reduceIte,
        show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, false_and, and_false,
        mul16_smul_right]
    · rw [had, hbc, hone]
      funext w; ext <;> simp only [Pi.add_apply, smul16, qiMul, Prod.fst_add, Prod.snd_add] <;> ring
    · rw [hab, hba]
      funext w; ext <;> simp only [Pi.add_apply, Pi.zero_apply, smul16, qiMul,
        Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] <;> ring
    · rw [hcd, hdc]
      funext w; ext <;> simp only [Pi.add_apply, Pi.zero_apply, smul16, qiMul,
        Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] <;> ring
    · rw [hcb, hda, hone]
      funext w; ext <;> simp only [Pi.add_apply, smul16, qiMul, Prod.fst_add, Prod.snd_add] <;> ring
  · rintro ⟨h, hhadd, hhsmul, hh1, hrinv⟩
    have h12 := congrFun hrinv ⟨12, by decide⟩
    rw [hba, hbc, hda, hdc, hone] at h12
    have he5 : e16 5 ⟨12, by decide⟩ = (0, 0) := by simp [e16]
    have he12 : e16 12 ⟨12, by decide⟩ = (1, 0) := by simp [e16]
    have he0 : e16 0 ⟨12, by decide⟩ = (0, 0) := by simp [e16]
    have he11 : e16 11 ⟨12, by decide⟩ = (0, 0) := by simp [e16]
    simp only [Pi.add_apply, smul16, he5, he12, he0, he11,
      qiMul_zero_right, qiMul_one_right, Prod.mk_add_mk, add_zero, zero_add] at h12
    have hhad : h (mul16 (U16 0 0) (U16 1 1)) =
        (1, 0) + qiMul (0, 1) (h (e16 12)) := by
      rw [had, ← hone, hhadd, hh1, hhsmul]
    rw [hhad] at h12
    set z := h (e16 12)
    have hfst := congrArg Prod.fst h12
    simp only [qiMul, Prod.fst_add] at hfst
    have h10 : (1 : ℚ) = 0 := by
      calc (1 : ℚ) = 0 + (1 + (0 * z.1 - 1 * z.2)) + (z.1 * 0 - z.2 * -1) + 0 := by ring
        _ = 0 := hfst
    exact one_ne_zero h10

end OMA_mo_229050_Proof

theorem OMA.solution : type_of% @OMA.S_mo_229050.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K _ q qinv hq
    exact OMA_mo_229050_Proof.jimboR_qybe q qinv hq
  · intro K H _ _ _ q qinv hq U
    refine ⟨OMA_mo_229050_Proof.rtt_iff_manin q qinv hq U, fun hrtt => ?_⟩
    have hman := (OMA_mo_229050_Proof.rtt_iff_manin q qinv hq U).mp hrtt
    exact ⟨OMA_mo_229050_Proof.qDet_central q qinv hq U hman,
      fun hdet => OMA_mo_229050_Proof.qDet_antipode q qinv hq U hman hdet⟩
  · intro K H _ _ _ d U S h hcorep hhaar P hP
    exact OMA_mo_229050_Proof.maschke_cosemisimple U S h hcorep hhaar P hP
  · exact OMA_mo_229050_Proof.c4_cosemisimple_frt
  · intro K H _ _ _ q qinv hq U h hrtt hdet hhadd hhsmul hh1 hrinv hli
    exact OMA_mo_229050_Proof.root_of_unity_haar_obstruction q qinv hq U h hrtt hdet
      hhadd hhsmul hh1 hrinv hli
  · exact ⟨OMA_mo_229050_Proof.mul16_assoc, OMA_mo_229050_Proof.mul16_one,
      OMA_mo_229050_Proof.h16_frt_and_no_haar⟩
