import OMAStatements.S_mo_192279
import Mathlib
open Fin

open Finset

-- Problem mo-192279: the independence number of the Hamming graph H(d, q) is q^(d-1) (d, q >= 1).
-- Upstream: statements/mo-192279.lean (declaration OMA.S_mo_192279.main)
--
-- Proof. Write d = n + 1.
-- Upper bound: two different words of an independent set cannot agree in the last n coordinates (they would
-- differ in exactly one coordinate), so forgetting the first coordinate is injective on the set, into a set
-- of q^n words.
-- Lower bound: to each word y of length n attach a first letter c(y) such that the sum of all n + 1 letters
-- is divisible by q. These q^n words form an independent set: if two of them differed in exactly one
-- coordinate i0, their coordinate sums would differ by the difference of two different letters, which is not
-- divisible by q, while both sums are divisible by q.

open OMA.S_mo_192279

def cs (n q : ℕ) (hq : 0 < q) (y : Fin n → Fin q) : Fin q :=
  ⟨(∑ i, (q - (y i).1)) % q, Nat.mod_lt _ hq⟩

def phi (n q : ℕ) (hq : 0 < q) (y : Fin n → Fin q) : Fin (n + 1) → Fin q :=
  Fin.cons (cs n q hq y) y

lemma phi_zero (n q : ℕ) (hq : 0 < q) (y : Fin n → Fin q) :
    (phi n q hq y 0).1 = (∑ i, (q - (y i).1)) % q := by
  have h : phi n q hq y 0 = cs n q hq y := cons_zero _ _
  rw [h]
  rfl

lemma phi_succ (n q : ℕ) (hq : 0 < q) (y : Fin n → Fin q) (i : Fin n) :
    phi n q hq y i.succ = y i := cons_succ _ _ _

lemma phi_injective (n q : ℕ) (hq : 0 < q) : Function.Injective (phi n q hq) := by
  intro y y' h
  funext i
  rw [← phi_succ n q hq y i, ← phi_succ n q hq y' i, h]

lemma phi_sum (n q : ℕ) (hq : 0 < q) (y : Fin n → Fin q) :
    (∑ i : Fin (n + 1), (phi n q hq y i).1) % q = 0 := by
  rw [sum_univ_succ, phi_zero]
  have hs : ∑ i : Fin n, (phi n q hq y i.succ).1 = ∑ i : Fin n, (y i).1 :=
    sum_congr rfl (fun i _ => by rw [phi_succ])
  rw [hs, Nat.mod_add_mod, ← sum_add_distrib]
  have h1 : ∑ i : Fin n, (q - (y i).1 + (y i).1) = ∑ _i : Fin n, q :=
    sum_congr rfl (fun i _ => Nat.sub_add_cancel (y i).isLt.le)
  rw [h1]
  simp

lemma phi_indep (n q : ℕ) (hq : 0 < q) : IsIndep (n + 1) q (univ.image (phi n q hq)) := by
  intro x hx x' hx' hcard
  rw [mem_image] at hx hx'
  obtain ⟨y, -, rfl⟩ := hx
  obtain ⟨y', -, rfl⟩ := hx'
  rw [card_eq_one] at hcard
  obtain ⟨i0, hi0⟩ := hcard
  have hne : phi n q hq y i0 ≠ phi n q hq y' i0 := by
    have h : i0 ∈ univ.filter (fun i => phi n q hq y i ≠ phi n q hq y' i) := by
      rw [hi0]
      exact mem_singleton_self i0
    exact (mem_filter.1 h).2
  have heq : ∀ i, i ≠ i0 → phi n q hq y i = phi n q hq y' i := by
    intro i hi
    by_contra h
    have h2 : i ∈ univ.filter (fun i => phi n q hq y i ≠ phi n q hq y' i) :=
      mem_filter.2 ⟨mem_univ i, h⟩
    rw [hi0, mem_singleton] at h2
    exact hi h2
  have s1 := phi_sum n q hq y
  have s2 := phi_sum n q hq y'
  rw [← add_sum_erase univ (fun i => (phi n q hq y i).1) (mem_univ i0)] at s1
  rw [← add_sum_erase univ (fun i => (phi n q hq y' i).1) (mem_univ i0)] at s2
  have herase : ∑ i ∈ univ.erase i0, (phi n q hq y i).1 =
      ∑ i ∈ univ.erase i0, (phi n q hq y' i).1 :=
    sum_congr rfl (fun i hi => by rw [heq i (ne_of_mem_erase hi)])
  rw [herase] at s1
  have hmod : (phi n q hq y i0).1 + ∑ i ∈ univ.erase i0, (phi n q hq y' i).1 ≡
      (phi n q hq y' i0).1 + ∑ i ∈ univ.erase i0, (phi n q hq y' i).1 [MOD q] :=
    s1.trans s2.symm
  have h3 : (phi n q hq y i0).1 % q = (phi n q hq y' i0).1 % q := Nat.ModEq.add_right_cancel' _ hmod
  rw [Nat.mod_eq_of_lt (phi n q hq y i0).isLt, Nat.mod_eq_of_lt (phi n q hq y' i0).isLt] at h3
  exact hne (Fin.ext h3)

lemma upper (n q : ℕ) (A : Finset (Fin (n + 1) → Fin q)) (hA : IsIndep (n + 1) q A) :
    A.card ≤ q ^ n := by
  have hinj : Set.InjOn (fun x : Fin (n + 1) → Fin q => fun i : Fin n => x i.succ) (A : Set _) := by
    intro x hx y hy hxy
    have hsub : univ.filter (fun i => x i ≠ y i) ⊆ {0} := by
      intro i hi
      rw [mem_filter] at hi
      rw [mem_singleton]
      rcases eq_zero_or_eq_succ i with h | ⟨j, rfl⟩
      · exact h
      · exact absurd (congrFun hxy j) hi.2
    have hcard := card_le_card hsub
    rw [card_singleton] at hcard
    have h1 := hA x hx y hy
    have h0 : (univ.filter (fun i => x i ≠ y i)).card = 0 := by omega
    rw [card_eq_zero] at h0
    funext i
    by_contra hne
    have h2 : i ∈ univ.filter (fun i => x i ≠ y i) :=
      mem_filter.2 ⟨mem_univ i, hne⟩
    rw [h0] at h2
    exact notMem_empty i h2
  have h := card_le_card_of_injOn (s := A) (t := univ)
    (fun x : Fin (n + 1) → Fin q => fun i : Fin n => x i.succ) (fun x _ => mem_coe.2 (mem_univ _)) hinj
  rw [card_univ] at h
  simpa using h

theorem OMA.solution : type_of% @OMA.S_mo_192279.main := by
  intro d q hd hq
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ d)
  have e : n + 1 - 1 = n := rfl
  rw [e]
  refine ⟨⟨univ.image (phi n q hq), phi_indep n q hq, ?_⟩, fun A hA => upper n q A hA⟩
  rw [card_image_of_injective _ (phi_injective n q hq), card_univ]
  simp
