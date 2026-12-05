import OMAStatements.S_arxiv_2408_06530
import Mathlib
namespace OMA.X_arxiv_2408_06530
open Finset Pointwise
def frob {R : Type} [CommRing R] (I : Ideal R) (q : ℕ) : Ideal R :=
  Ideal.span ((fun x : R => x ^ q) '' (I : Set R))

theorem pow_eq {R : Type} [CommRing R] (s : Set R) (n : ℕ) :
    Ideal.span s ^ n = Ideal.span (s ^ n) := Submodule.span_pow s n

theorem prod_eq {R : Type} [CommRing R] {h N : ℕ} (g : Fin h → R) (c : Fin N → Fin h) :
    ∏ j, g (c j) = ∏ i, g i ^ (univ.filter (fun j => c j = i)).card := by
  rw [← Finset.prod_fiberwise univ c (fun j => g (c j))]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Finset.prod_congr rfl (fun j hj => by rw [(Finset.mem_filter.1 hj).2]), Finset.prod_const]

theorem sum_eq {h N : ℕ} (c : Fin N → Fin h) :
    ∑ i, (univ.filter (fun j => c j = i)).card = N := by
  rw [← Finset.card_eq_sum_card_fiberwise (fun j _ => Finset.mem_univ (c j))]
  simp

theorem key {R : Type} [CommRing R] {h : ℕ} (g : Fin h → R) (q ℓ : ℕ) (hq : 0 < q)
    (c : Fin (ℓ * q + h * (q - 1) + 1) → Fin h) :
    ∏ j, g (c j) ∈ frob (Ideal.span (Set.range g) ^ (ℓ + 1)) q := by
  set I := Ideal.span (Set.range g)
  set a : Fin h → ℕ := fun i => (univ.filter (fun j => c j = i)).card with ha
  have hs : ∑ i, a i = ℓ * q + h * (q - 1) + 1 := sum_eq c
  have hsplit : ∀ i, g i ^ a i = (g i ^ (a i / q)) ^ q * g i ^ (a i % q) := by
    intro i
    rw [← pow_mul, ← pow_add, Nat.mul_comm, Nat.div_add_mod]
  rw [prod_eq, Finset.prod_congr rfl (fun i _ => hsplit i), Finset.prod_mul_distrib,
    Finset.prod_pow]
  apply Ideal.mul_mem_right
  apply Ideal.subset_span
  refine ⟨_, ?_, rfl⟩
  have hmem : ∏ i, g i ^ (a i / q) ∈ I ^ (∑ i, a i / q) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Ideal.prod_mem_prod (fun i _ => Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self (f := g) i)) _)
  refine Ideal.pow_le_pow_right ?_ hmem
  have h1 : ∑ i, a i = q * ∑ i, a i / q + ∑ i, a i % q := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => (Nat.div_add_mod _ _).symm)
  have h2 : ∑ i, a i % q ≤ h * (q - 1) := by
    have := Finset.sum_le_card_nsmul univ (fun i => a i % q) (q - 1)
      (fun i _ => Nat.le_sub_one_of_lt (Nat.mod_lt _ hq))
    simpa using this
  by_contra hc
  have h3 : q * ∑ i, a i / q ≤ q * ℓ := Nat.mul_le_mul_left q (by omega)
  rw [Nat.mul_comm q ℓ] at h3
  omega
end OMA.X_arxiv_2408_06530

open OMA.X_arxiv_2408_06530 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2408_06530.main := by
  intro R _ p hp _ h g e ℓ I q
  have hq : 0 < q := pow_pos hp.pos e
  constructor
  · show Ideal.span (Set.range g) ^ _ ≤ _
    rw [pow_eq, Ideal.span_le]
    intro x hx
    obtain ⟨f, rfl⟩ := Set.mem_pow.1 hx
    rw [List.prod_ofFn]
    choose c hc using fun j => (f j).2
    have : (fun j => ((f j : R))) = fun j => g (c j) := funext fun j => (hc j).symm
    rw [this]
    exact key g q ℓ hq c
  · show Ideal.span _ ≤ _
    rw [Ideal.span_le]
    rintro _ ⟨x, hx, rfl⟩
    show x ^ q ∈ I ^ ((ℓ + 1) * q)
    rw [pow_mul]
    exact Ideal.pow_mem_pow hx q
