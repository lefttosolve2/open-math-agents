import OMAStatements.S_arxiv_2408_06530
import Mathlib

open scoped BigOperators
open OMA.S_arxiv_2408_06530

private lemma monoTest {R : Type} [CommRing R] {h : ℕ} (g : Fin h → R) (n : ℕ) (J : Ideal R)
    (H : ∀ a : Fin h → ℕ, ∑ i, a i = n → (∏ i, g i ^ a i) ∈ J) :
    Ideal.span (Set.range g) ^ n ≤ J := by
  classical
  induction n generalizing J with
  | zero =>
    intro x _
    simpa using J.mul_mem_left x (H (fun _ => 0) (by simp))
  | succ n ih =>
    rw [pow_succ, Ideal.mul_le]
    intro x hx y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j,rfl⟩ := hz
      let L : Ideal R :=
        { carrier := {z | z * g j ∈ J}
          zero_mem' := by simp
          add_mem' := by intro a b ha hb; change (a+b)*g j ∈ J; simpa [add_mul] using J.add_mem ha hb
          smul_mem' := by intro r a ha; change (r*a)*g j ∈ J; rw [mul_assoc]; exact J.mul_mem_left r ha }
      apply ih L _ hx
      intro a ha
      change (∏ i, g i ^ a i) * g j ∈ J
      have he (i : Fin h) : g i ^ (if i = j then 1 else 0 : ℕ) = if i = j then g j else 1 := by split_ifs with h <;> simp_all
      simpa only [pow_add, Finset.prod_mul_distrib, he, Finset.prod_ite_eq', Finset.mem_univ, ite_true] using H (fun i => a i + if i = j then 1 else 0) (by simp [Finset.sum_add_distrib, ha])
    | zero => simp
    | add a b _ _ ha hb => simpa [mul_add] using J.add_mem ha hb
    | smul r a _ ha => simpa [smul_eq_mul, mul_left_comm] using J.mul_mem_left r ha

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_06530.main := by
  intro R _ p hp hc h g e l
  dsimp only
  constructor
  · apply monoTest
    intro a ha
    let q := p ^ e
    have hq : 0 < q := pow_pos hp.pos _
    have hd : l + 1 ≤ ∑ i, a i / q := by
      have he : (∑ i, a i) = (∑ i, a i / q) * q + ∑ i, a i % q := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
      have hb : (∑ i, a i % q) ≤ h * (q-1) := by
        calc _ ≤ ∑ _i : Fin h, (q-1) := Finset.sum_le_sum fun i _ => by have := Nat.mod_lt (a i) hq; omega
             _ = _ := by simp
      change ∑ i, a i = l*q + h*(q-1)+1 at ha
      by_contra! hh
      have hmul := Nat.mul_le_mul_right q (show (∑ i, a i / q) ≤ l by omega)
      omega
    let I := Ideal.span (Set.range g)
    have hm : (∏ i, g i ^ (a i / q)) ∈ I ^ (∑ i, a i / q) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      apply Ideal.prod_mem_prod
      intro i _
      exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i) : g i ∈ I) _
    have hf := Ideal.subset_span (s := (fun x : R => x ^ q) '' ((I ^ (l+1) : Ideal R) : Set R)) (Set.mem_image_of_mem _ (Ideal.pow_le_pow_right hd hm))
    have ht := (frobeniusPower (I ^ (l+1)) q).mul_mem_left (∏ i, g i ^ (a i % q)) hf
    convert ht using 1
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← pow_mul, ← pow_add, Nat.mul_comm (a i / q), Nat.mod_add_div]
  · apply Ideal.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    rw [pow_mul]
    exact Ideal.pow_mem_pow hx _
