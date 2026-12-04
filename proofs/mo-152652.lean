import OMAStatements.S_mo_152652
import Mathlib

/-!
The natural numbers satisfy the axioms by definition of `+` and `*` and by induction for
reachability. For a model `(A, z, s, add, mul)` let `f n` be the `n`-th iterate of `s` at `z`.
It is injective because `s` is injective and never takes the value `z`, and surjective because
every element is reachable from `z` by `s`. The recursion equations for `add` and `mul` give the
compatibility with `+` and `*` by induction on the second argument. Any equivalence with
`e 0 = z` and `e (n + 1) = s (e n)` agrees with `f` by induction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_152652.main := by
  refine ⟨⟨Nat.succ_injective, Nat.succ_ne_zero, ?_, fun _ => rfl, fun _ _ => rfl, fun _ => rfl,
    fun _ _ => rfl⟩, ?_⟩
  · intro x
    induction x with
    | zero => exact Relation.ReflTransGen.refl
    | succ n ih => exact ih.tail rfl
  · intro A z s add mul hA
    obtain ⟨hinj, hne, hgen, ha0, has, hm0, hms⟩ := hA
    obtain ⟨f, hf0, hfs⟩ : ∃ f : ℕ → A, f 0 = z ∧ ∀ n, f (n + 1) = s (f n) :=
      ⟨fun n => s^[n] z, rfl, fun n => Function.iterate_succ_apply' s n z⟩
    have finj : Function.Injective f := by
      intro m
      induction m with
      | zero =>
        intro n hmn
        cases n with
        | zero => rfl
        | succ n =>
          rw [hf0, hfs] at hmn
          exact absurd hmn.symm (hne _)
      | succ m ih =>
        intro n hmn
        cases n with
        | zero =>
          rw [hf0, hfs] at hmn
          exact absurd hmn (hne _)
        | succ n =>
          rw [hfs, hfs] at hmn
          rw [ih (hinj hmn)]
    have fsurj : Function.Surjective f := by
      intro x
      induction hgen x with
      | refl => exact ⟨0, hf0⟩
      | tail _ hbc ih =>
        obtain ⟨n, hn⟩ := ih
        refine ⟨n + 1, ?_⟩
        rw [hfs, hn]
        exact hbc
    have hadd : ∀ m n, f (m + n) = add (f m) (f n) := by
      intro m n
      induction n with
      | zero => rw [Nat.add_zero, hf0, ha0]
      | succ n ih => rw [← Nat.add_assoc, hfs, hfs, ih, has]
    have hmul : ∀ m n, f (m * n) = mul (f m) (f n) := by
      intro m n
      induction n with
      | zero => rw [Nat.mul_zero, hf0, hm0]
      | succ n ih => rw [mul_add_one, hadd, ih, hfs, hms]
    refine ⟨Equiv.ofBijective f ⟨finj, fsurj⟩, ⟨hf0, hfs, hadd, hmul⟩, ?_⟩
    rintro e' ⟨h0, hs', -, -⟩
    refine Equiv.ext fun n => ?_
    show e' n = f n
    induction n with
    | zero => rw [h0, hf0]
    | succ n ih => rw [hs', hfs, ih]
