import Mathlib

/-! Source: https://mathoverflow.net/questions/44753 -/

open Filter Topology

namespace OMA.S_mo_44753

inductive Expr where
  | var
  | const (c : ℂ)
  | neg (f : Expr)
  | add (f g : Expr)
  | mul (f g : Expr)
  | div (f g : Expr)
  | exp (f : Expr)
  | log (f : Expr)

noncomputable def Expr.eval : Expr → ℂ → ℂ
  | .var, z => z
  | .const c, _ => c
  | .neg f, z => -f.eval z
  | .add f g, z => f.eval z + g.eval z
  | .mul f g, z => f.eval z * g.eval z
  | .div f g, z => f.eval z / g.eval z
  | .exp f, z => Complex.exp (f.eval z)
  | .log f, z => Complex.log (f.eval z)

/-- Evaluation to the dual number a + bε. The flag is true precisely when
the evaluation contains no division of one pure infinitesimal by another. -/
inductive DualEval : Expr → ℂ → ℂ → Bool → Prop where
  | var : DualEval .var 0 1 true
  | const (c : ℂ) : DualEval (.const c) c 0 true
  | neg {f : Expr} {a b : ℂ} {r : Bool} : DualEval f a b r → DualEval (.neg f) (-a) (-b) r
  | add {f g : Expr} {a b c d : ℂ} {r s : Bool} : DualEval f a b r → DualEval g c d s →
      DualEval (.add f g) (a + c) (b + d) (r && s)
  | mul {f g : Expr} {a b c d : ℂ} {r s : Bool} : DualEval f a b r → DualEval g c d s →
      DualEval (.mul f g) (a * c) (b * c + a * d) (r && s)
  | div {f g : Expr} {a b c d : ℂ} {r s : Bool} : DualEval f a b r → DualEval g c d s → c ≠ 0 →
      DualEval (.div f g) (a / c) ((b * c - a * d) / c ^ 2) (r && s)
  | divInf {f g : Expr} {b d : ℂ} : DualEval f 0 b true → DualEval g 0 d true → d ≠ 0 →
      DualEval (.div f g) (b / d) 0 false
  | exp {f : Expr} {a b : ℂ} {r : Bool} : DualEval f a b r →
      DualEval (.exp f) (Complex.exp a) (Complex.exp a * b) r
  | log {f : Expr} {a b : ℂ} {r : Bool} : DualEval f a b r → a ∈ Complex.slitPlane →
      DualEval (.log f) (Complex.log a) (a⁻¹ * b) r

/-- Under the prescribed rules for evaluating the expression on dual
numbers, the complex limit equals the standard part of the result. -/
theorem main : ∀ (f : Expr) (a b : ℂ) (regular : Bool), DualEval f a b regular →
    Tendsto f.eval (𝓝[≠] (0 : ℂ)) (𝓝 a) := by sorry

end OMA.S_mo_44753
