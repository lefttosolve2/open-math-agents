import OMAStatements.S_mo_229179
import Mathlib

/-!
Bass's theorem.

(⇒) If `J · M = M` and `M ≠ 0`, then from `c • y ≠ 0` and `y ∈ J · M` we find `b ∈ J` and `z`
with `(c * b) • z ≠ 0`; iterating from `1 • x₀ ≠ 0` gives a sequence in `J` with no vanishing
initial product.

(⇐) Given a sequence `a` in `J` with no vanishing initial product, take sequences `ℕ → R` modulo
eventually zero ones, and `v n k = a n * a (n+1) * ... * a (k-1)`.  Then `v n ≡ a n • v (n+1)`,
so the span `M` of the classes of the `v n` satisfies `J · M = M`, and the class of `v 0`
(the sequence of initial products) is nonzero.
-/

open OMA.S_mo_229179

private lemma seqProd_shift {R : Type} [Ring R] (b : ℕ → R) (j : ℕ) :
    b 0 * seqProd (fun i => b (i + 1)) j = seqProd b (j + 1) := by
  induction j with
  | zero => simp [seqProd]
  | succ j ih =>
    show b 0 * (seqProd (fun i => b (i + 1)) j * b (j + 1)) = seqProd b (j + 1) * b (j + 1)
    rw [← mul_assoc, ih]

private lemma jac_mul {R : Type} [Ring R] (r : R) {b : R} (hb : b ∈ jacobsonRadical R) :
    r * b ∈ jacobsonRadical R := by
  intro s
  have := hb (s * r)
  rwa [mul_assoc] at this

private lemma step {R : Type} [Ring R] {M : Type} [AddCommGroup M] [Module R M]
    (hM : smulSubmodule (jacobsonRadical R) M = ⊤) (y : M) :
    ∀ c : R, c • y ≠ 0 → ∃ b, b ∈ jacobsonRadical R ∧ ∃ z : M, (c * b) • z ≠ 0 := by
  have hy : y ∈ smulSubmodule (jacobsonRadical R) M := hM ▸ Submodule.mem_top
  unfold smulSubmodule at hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, hr, m, rfl⟩ := hx
    intro c hc
    exact ⟨r, hr, m, by rwa [mul_smul]⟩
  | zero =>
    intro c hc
    simp at hc
  | add x y _ _ hx hy =>
    intro c hc
    rw [smul_add] at hc
    by_cases h : c • x = 0
    · rw [h, zero_add] at hc
      exact hy c hc
    · exact hx c h
  | smul r x _ hx =>
    intro c hc
    rw [smul_smul] at hc
    obtain ⟨b, hb, z, hz⟩ := hx (c * r) hc
    exact ⟨r * b, jac_mul r hb, z, by rwa [← mul_assoc]⟩

theorem OMA.solution : type_of% @OMA.S_mo_229179.main := by
  intro R _
  constructor
  · intro hT M _ _ hM
    by_contra hns
    rw [not_subsingleton_iff_nontrivial] at hns
    obtain ⟨x0, hx0⟩ := exists_ne (0 : M)
    choose B hB Z hZ using
      fun p : {p : R × M // p.1 • p.2 ≠ 0} => step hM p.1.2 p.1.1 p.2
    let s : ℕ → {p : R × M // p.1 • p.2 ≠ 0} := fun n =>
      Nat.rec ⟨(1, x0), by simpa using hx0⟩ (fun _ q => ⟨(q.1.1 * B q, Z q), hZ q⟩) n
    let a : ℕ → R := fun n => B (s n)
    have hs : ∀ n, (s n).1.1 = seqProd a n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        show (s n).1.1 * B (s n) = seqProd a n * a n
        rw [ih]
    obtain ⟨n, hn⟩ := hT a (fun k => hB (s k))
    have := (s n).2
    rw [hs n, hn, zero_smul] at this
    exact this rfl
  · intro hN
    by_contra hT
    unfold IsLeftTNilpotent at hT
    push Not at hT
    obtain ⟨a, ha, hne⟩ := hT
    let Z : Submodule R (ℕ → R) :=
      { carrier := {x | ∀ᶠ k in Filter.atTop, x k = 0}
        add_mem' := by
          intro x y hx hy
          filter_upwards [hx, hy] with k h1 h2
          simp [h1, h2]
        zero_mem' := Filter.Eventually.of_forall fun _ => rfl
        smul_mem' := by
          intro c x hx
          filter_upwards [hx] with k h1
          simp [h1] }
    let v : ℕ → ℕ → R := fun n k => seqProd (fun i => a (n + i)) (k - n)
    have hv : ∀ n, v n - a n • v (n + 1) ∈ Z := by
      intro n
      show ∀ᶠ k in Filter.atTop, (v n - a n • v (n + 1)) k = 0
      filter_upwards [Filter.eventually_ge_atTop (n + 1)] with k hk
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, v]
      have e : k - n = (k - (n + 1)) + 1 := by omega
      rw [e, ← seqProd_shift]
      simp only [add_zero]
      have : (fun i => a (n + 1 + i)) = (fun i => a (n + (i + 1))) := by
        funext i; congr 1; omega
      rw [this, sub_self]
    let g : ℕ → (ℕ → R) ⧸ Z := fun n => Submodule.Quotient.mk (v n)
    let M := Submodule.span R (Set.range g)
    have hg : ∀ n, g n = a n • g (n + 1) := by
      intro n
      show Submodule.Quotient.mk (v n) = a n • Submodule.Quotient.mk (v (n + 1))
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
      exact hv n
    have htop : smulSubmodule (jacobsonRadical R) M = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨x, hx⟩ -
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨n, rfl⟩ := hx
        apply Submodule.subset_span
        refine ⟨a n, ha n, ⟨g (n + 1), Submodule.subset_span ⟨n + 1, rfl⟩⟩, ?_⟩
        apply Subtype.ext
        simp only [SetLike.val_smul]
        exact hg n
      | zero => exact Submodule.zero_mem _
      | add x y hx' hy' hx hy =>
        have : (⟨x + y, Submodule.add_mem _ hx' hy'⟩ : M) = ⟨x, hx'⟩ + ⟨y, hy'⟩ := rfl
        rw [this]
        exact Submodule.add_mem _ hx hy
      | smul r x hx' hx =>
        have : (⟨r • x, Submodule.smul_mem _ r hx'⟩ : M) = r • ⟨x, hx'⟩ := rfl
        rw [this]
        exact Submodule.smul_mem _ r hx
    have hsub := hN M htop
    have h0 : (⟨g 0, Submodule.subset_span ⟨0, rfl⟩⟩ : M) = 0 := Subsingleton.elim _ _
    have h1 : g 0 = 0 := congrArg Subtype.val h0
    have h2 : v 0 ∈ Z := (Submodule.Quotient.mk_eq_zero Z).1 h1
    obtain ⟨k, hk⟩ := (show ∀ᶠ k in Filter.atTop, v 0 k = 0 from h2).exists
    apply hne k
    simpa [v] using hk
