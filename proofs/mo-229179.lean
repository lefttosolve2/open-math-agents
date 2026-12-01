import OMAStatements.S_mo_229179
import Mathlib

/-!
# Bass's lemma: `J(R)` is left `T`-nilpotent iff `J M = M` forces `M = 0`

* **Forward.** Let `J M = M` and `m ≠ 0`. If `p • m ≠ 0`, then, since `J` is stable under left
  multiplication, `m` is a finite sum of elements `b • m'` with `b ∈ J`, so `(p b) • m' ≠ 0` for
  one of them. Starting from `1 • m ≠ 0` this produces a sequence `a 0, a 1, …` in `J` all of
  whose products `a 0 ⋯ a (n - 1)` are nonzero.
* **Backward.** Let `a` be a sequence in `J` with all products nonzero. Let `M` be the module of
  sequences `s : ℕ → R` with `s (n + 1) = s n * a n` for large `n`, modulo the sequences that
  vanish for large `n` (the direct limit of `R → R → ⋯`, right multiplications by the `a n`).
  A sequence compatible from `N` on is, eventually, `s N • (a N • e)` with `e` the sequence
  `1, a (N + 1), a (N + 1) a (N + 2), …` starting at `N + 1`; hence `J M = M`. The sequence of the
  products `a 0 ⋯ a (n - 1)` never vanishes, so `M ≠ 0`.
-/

namespace MO229179

open OMA.S_mo_229179

variable {R : Type} [Ring R]

theorem mul_mem_jac {b : R} (hb : b ∈ jacobsonRadical R) (r : R) :
    r * b ∈ jacobsonRadical R := by
  intro s
  have h := hb (s * r)
  rwa [mul_assoc] at h

/-- One step of the forward construction. -/
theorem step {M : Type} [AddCommGroup M] [Module R M]
    (hM : smulSubmodule (jacobsonRadical R) M = ⊤) (p : R) (m : M) (hpm : p • m ≠ 0) :
    ∃ b : R, b ∈ jacobsonRadical R ∧ ∃ m' : M, (p * b) • m' ≠ 0 := by
  by_contra hcon
  push Not at hcon
  let N : Submodule R M :=
    { carrier := {x | ∀ r : R, (p * r) • x = 0}
      add_mem' := by
        intro x y hx hy r
        rw [smul_add, hx r, hy r, add_zero]
      zero_mem' := by
        intro r
        rw [smul_zero]
      smul_mem' := by
        intro c x hx r
        rw [smul_smul, mul_assoc]
        exact hx (r * c) }
  have hle : smulSubmodule (jacobsonRadical R) M ≤ N := by
    unfold smulSubmodule
    rw [Submodule.span_le]
    rintro x ⟨b, hb, m', rfl⟩ r
    rw [smul_smul, mul_assoc]
    exact hcon (r * b) (mul_mem_jac hb r) m'
  have hm : m ∈ N := hle (by rw [hM]; exact Submodule.mem_top)
  have h1 := hm 1
  rw [mul_one] at h1
  exact hpm h1

theorem forward (hT : IsLeftTNilpotent (jacobsonRadical R)) (M : Type) [AddCommGroup M]
    [Module R M] (hM : smulSubmodule (jacobsonRadical R) M = ⊤) : Subsingleton M := by
  by_contra hns
  rw [not_subsingleton_iff_nontrivial] at hns
  obtain ⟨m0, hm0⟩ := exists_ne (0 : M)
  choose b hbJ m' hne using
    fun (x : {x : R × M // x.1 • x.2 ≠ 0}) => step hM x.1.1 x.1.2 x.2
  let nxt : {x : R × M // x.1 • x.2 ≠ 0} → {x : R × M // x.1 • x.2 ≠ 0} :=
    fun x => ⟨(x.1.1 * b x, m' x), hne x⟩
  let s0 : {x : R × M // x.1 • x.2 ≠ 0} := ⟨(1, m0), by rw [one_smul]; exact hm0⟩
  have hs : ∀ n, seqProd (fun n => b (nxt^[n] s0)) n = (nxt^[n] s0).1.1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show seqProd (fun n => b (nxt^[n] s0)) n * b (nxt^[n] s0) = (nxt^[n + 1] s0).1.1
      rw [ih, Function.iterate_succ_apply']
  obtain ⟨n, hn⟩ := hT (fun n => b (nxt^[n] s0)) (fun k => hbJ (nxt^[k] s0))
  rw [hs n] at hn
  have h2 := (nxt^[n] s0).2
  rw [hn, zero_smul] at h2
  exact h2 rfl

/-- The sequences that vanish for large `n`. -/
def Z (R : Type) [Ring R] : Submodule R (ℕ → R) where
  carrier := {s | ∃ N, ∀ n, N ≤ n → s n = 0}
  add_mem' := by
    rintro s t ⟨N, hN⟩ ⟨N', hN'⟩
    refine ⟨max N N', fun n hn => ?_⟩
    rw [Pi.add_apply, hN n (le_of_max_le_left hn), hN' n (le_of_max_le_right hn), add_zero]
  zero_mem' := ⟨0, fun n _ => rfl⟩
  smul_mem' := by
    rintro c s ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rw [Pi.smul_apply, hN n hn, smul_zero]

/-- The sequences with `s (n + 1) = s n * a n` for large `n`. -/
def C (a : ℕ → R) : Submodule R (ℕ → R) where
  carrier := {s | ∃ N, ∀ n, N ≤ n → s (n + 1) = s n * a n}
  add_mem' := by
    rintro s t ⟨N, hN⟩ ⟨N', hN'⟩
    refine ⟨max N N', fun n hn => ?_⟩
    rw [Pi.add_apply, Pi.add_apply, hN n (le_of_max_le_left hn),
      hN' n (le_of_max_le_right hn), add_mul]
  zero_mem' := ⟨0, fun n _ => by rw [Pi.zero_apply, Pi.zero_apply, zero_mul]⟩
  smul_mem' := by
    rintro c s ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rw [Pi.smul_apply, Pi.smul_apply, hN n hn, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- The products `a K ⋯ a (K + j - 1)`. -/
def q (a : ℕ → R) (K : ℕ) : ℕ → R
  | 0 => 1
  | j + 1 => q a K j * a (K + j)

/-- The sequence `0, …, 0, 1, a K, a K a (K + 1), …` with the `1` at index `K`. -/
def e (a : ℕ → R) (K : ℕ) : ℕ → R := fun n => if K ≤ n then q a K (n - K) else 0

theorem e_self (a : ℕ → R) (K : ℕ) : e a K K = 1 := by
  simp [e, q]

theorem e_succ (a : ℕ → R) (K n : ℕ) (h : K ≤ n) : e a K (n + 1) = e a K n * a n := by
  have h1 : K ≤ n + 1 := by omega
  have h2 : n + 1 - K = (n - K) + 1 := by omega
  have h3 : K + (n - K) = n := by omega
  unfold e
  rw [if_pos h, if_pos h1, h2]
  show q a K (n - K) * a (K + (n - K)) = q a K (n - K) * a n
  rw [h3]

/-- The module of the backward direction. -/
abbrev Mod (a : ℕ → R) : Submodule R ((ℕ → R) ⧸ Z R) := (C a).map (Z R).mkQ

theorem smul_top (a : ℕ → R) (haJ : ∀ k, a k ∈ jacobsonRadical R) :
    smulSubmodule (jacobsonRadical R) (↥(Mod a)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨x, hx⟩ := x
  obtain ⟨s, hs, rfl⟩ := Submodule.mem_map.mp hx
  obtain ⟨N0, hN0⟩ := hs
  have hu : e a (N0 + 1) ∈ C a := ⟨N0 + 1, fun n hn => e_succ a (N0 + 1) n hn⟩
  have hkey : ∀ n, N0 + 1 ≤ n → s n = s N0 * (a N0 * e a (N0 + 1) n) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      rw [e_self, mul_one]
      exact hN0 N0 le_rfl
    | succ n hn ih =>
      rw [hN0 n (by omega), ih, e_succ a (N0 + 1) n hn, mul_assoc, mul_assoc]
  have hxy : (⟨(Z R).mkQ s, hx⟩ : ↥(Mod a))
      = s N0 • (a N0 • (⟨(Z R).mkQ (e a (N0 + 1)), Submodule.mem_map_of_mem hu⟩ : ↥(Mod a))) := by
    apply Subtype.ext
    show (Z R).mkQ s = s N0 • (a N0 • (Z R).mkQ (e a (N0 + 1)))
    rw [← map_smul, ← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    refine ⟨N0 + 1, fun n hn => ?_⟩
    show s n - s N0 * (a N0 * e a (N0 + 1) n) = 0
    rw [hkey n hn, sub_self]
  rw [hxy]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a N0, haJ N0, _, rfl⟩)

theorem backward (h : ∀ (M : Type) [AddCommGroup M] [Module R M],
    smulSubmodule (jacobsonRadical R) M = ⊤ → Subsingleton M) :
    IsLeftTNilpotent (jacobsonRadical R) := by
  intro a haJ
  by_contra hcon
  push Not at hcon
  have hsub := h (↥(Mod a)) (smul_top a haJ)
  have hmem : seqProd a ∈ C a := ⟨0, fun n _ => rfl⟩
  have heq := hsub.elim
    (⟨(Z R).mkQ (seqProd a), Submodule.mem_map_of_mem hmem⟩ : ↥(Mod a)) 0
  have h1 : (Z R).mkQ (seqProd a) = 0 := congrArg Subtype.val heq
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
  obtain ⟨N, hN⟩ := h1
  exact hcon N (hN N le_rfl)

end MO229179

theorem OMA.solution : type_of% @OMA.S_mo_229179.main :=
  fun _ _ => ⟨fun hT M _ _ hM => MO229179.forward hT M hM, MO229179.backward⟩
