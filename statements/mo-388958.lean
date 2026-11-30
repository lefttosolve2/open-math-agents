import Mathlib

/-!
# Canonical parabolics vs Levi subgroups

Source: https://mathoverflow.net/questions/388958
Credit: @pankajarm

What is stated: the question asks whether, for a reductive group G in characteristic zero,
every Levi subgroup arises as the degree zero part g_0 of the grading attached to a
Jacobson-Morozov sl_2-triple (the Levi factor of a canonical parabolic). The answer is no, and
the theorem records a concrete counterexample for G = GL_3 over the complex numbers, at the
level of Lie algebras: `levi` is the Levi subalgebra gl_2 x gl_1 of gl_3 (block diagonal
matrices with blocks of sizes 2 and 1), and `main` says that there is no sl_2-triple (e, h, f)
in gl_3 (that is [h,e] = 2e, [h,f] = -2f, [e,f] = h) and no invertible P such that
g_0 = {X | [h, X] = 0} equals the conjugate P levi P^{-1}. So no conjugate of this Levi
subalgebra is the g_0 of a Jacobson-Morozov triple.
Reading choices: G = GL_3(C), with Lie algebra the 3 x 3 complex matrices and bracket
[A,B] = AB - BA; g_0 is the zero eigenspace of ad h, i.e. the centraliser of h. The triple is
any sl_2-triple, including the zero triple attached to the trivial unipotent element (for
which g_0 is everything). Levi subgroups are taken up to conjugacy, which is why the
conjugating matrix P appears. Connected Levi subgroups of GL_3 correspond to their Lie
algebras, so the Lie algebra statement is the group statement.
Asks left out: a description of which Levi subgroups do arise for a general reductive G.
How it is settled: refuted (the general claim fails), by the counterexample proved in the
proof file: if the centraliser of h is gl_2 x gl_1 then h = diag(a, a, b) with a ≠ b, and the
triple relations force a = b = 0.
-/

namespace OMA.S_mo_388958

/-- The Levi subalgebra gl_2 x gl_1 of gl_3(ℂ): block diagonal matrices, blocks of size 2, 1. -/
def levi : Set (Matrix (Fin 3) (Fin 3) ℂ) :=
  {X | X 0 2 = 0 ∧ X 1 2 = 0 ∧ X 2 0 = 0 ∧ X 2 1 = 0}

theorem main :
    ¬ ∃ (e h f : Matrix (Fin 3) (Fin 3) ℂ) (P : (Matrix (Fin 3) (Fin 3) ℂ)ˣ),
      h * e - e * h = 2 • e ∧ h * f - f * h = -(2 • f) ∧ e * f - f * e = h ∧
      {X : Matrix (Fin 3) (Fin 3) ℂ | h * X - X * h = 0} =
        {X | ∃ Y ∈ levi, X = (P : Matrix (Fin 3) (Fin 3) ℂ) * Y *
          ((P⁻¹ : (Matrix (Fin 3) (Fin 3) ℂ)ˣ) : Matrix (Fin 3) (Fin 3) ℂ)} := by sorry

end OMA.S_mo_388958
