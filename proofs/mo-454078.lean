import OMAStatements.S_mo_454078
import Mathlib

/-!
Suppose every `v n` is carried by an automorphism of `H` to one of the finitely many tuples. One
tuple `T` then occurs for infinitely many `n`. Take one such index `n0` and two distinct elements
`a`, `b` identified by `v n0`. Take a later index `n1` with the same tuple at which `v n1` is
injective on `{a, b}`. The two homomorphisms `α n0 ∘ v n0` and `α n1 ∘ v n1` agree on the
generators, so they are equal, and therefore `v n1` identifies `a` and `b` as well.
-/

theorem OMA.solution : type_of% @OMA.S_mo_454078.main := by
  classical
  intro G H _ _ ι _ S0 hgen v _ hninj hev C
  by_contra hcon
  have h : ∀ n, ∃ α : H ≃* H, ∃ T ∈ C, (fun i => α (v n (S0 i))) = T := by
    intro n
    by_contra hn
    exact hcon ⟨n, fun α T hT hE => hn ⟨α, T, hT, hE⟩⟩
  choose α T hT hEq using h
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber (fun n => (⟨T n, hT n⟩ : C))
  have hs : ((fun n => (⟨T n, hT n⟩ : C)) ⁻¹' {y}).Infinite := Set.infinite_coe_iff.mp hy
  obtain ⟨n0, hn0⟩ := hs.nonempty
  obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp (hninj n0)
  obtain ⟨N, hN⟩ := hev {a, b}
  obtain ⟨n1, hn1, hlt⟩ := hs.exists_gt N
  have e0 : (⟨T n0, hT n0⟩ : C) = y := hn0
  have e1 : (⟨T n1, hT n1⟩ : C) = y := hn1
  have hT01 : T n0 = T n1 := congrArg Subtype.val (e0.trans e1.symm)
  have hHom : (α n0).toMonoidHom.comp (v n0) = (α n1).toMonoidHom.comp (v n1) := by
    refine MonoidHom.eq_of_eqOn_dense hgen ?_
    rintro _ ⟨i, rfl⟩
    exact congrFun ((hEq n0).trans (hT01.trans (hEq n1).symm)) i
  have h1 : α n0 (v n0 a) = α n1 (v n1 a) := DFunLike.congr_fun hHom a
  have h2 : α n0 (v n0 b) = α n1 (v n1 b) := DFunLike.congr_fun hHom b
  have hv : v n1 a = v n1 b := by
    apply (α n1).injective
    rw [← h1, ← h2, hab]
  exact hne (hN n1 hlt.le (by simp) (by simp) hv)
