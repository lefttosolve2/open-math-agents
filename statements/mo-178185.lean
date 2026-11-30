import Mathlib

/-!
# The target of a finite morphism $f$ is a dense open in $S$, can you extend $f$ to have target $S$?

Source: https://mathoverflow.net/questions/178185

Source statement (MathOverflow, posed by Question Mark): "Let $U$ be a quasi-compact open dense
subscheme of a scheme $S$ and let $X \rightarrow U$ be a finite surjective morphism. Does there
exist a finite morphism $Y \rightarrow S$ such that the $U$-scheme $Y_U$ is isomorphic to $X$?"
The source adds that one may, if it helps, assume all schemes Noetherian or all maps of finite
presentation.

Stated: the question as posed, in its natural universal reading (a proof answers it yes, a
counterexample answers it no): for every scheme S, every quasi-compact open dense subscheme U of
S, every scheme X and every finite surjective morphism f : X → U, there exist a scheme Y and a
finite morphism g : Y → S such that the U-scheme Y ×_S U is isomorphic to X over U, that is,
there is an isomorphism e : (Y ×_S U) ≅ X with e ≫ f = pullback.snd g U.ι.

Known (from the source's comments): when S is quasi-compact and quasi-separated (in particular
when S is Noetherian) the answer is yes, by Deligne's form of Zariski's Main Theorem
(EGA IV_4, 18.12.13). That comment does not cover an arbitrary scheme S, and the optional
extra hypotheses of the source (Noetherian, finite presentation) are not assumed here: the
statement is the unrestricted one, for an arbitrary scheme S.

Conventions.
- All schemes live in one universe. The fibre product Y ×_S U is taken in schemes; U is the
  open subscheme `U.toScheme` with inclusion `U.ι`.
- "Quasi-compact open subscheme" has its standard meaning: the open set U is quasi-compact
  (`IsCompact (U : Set S)`, i.e. U is a quasi-compact scheme). This is not the same as asking
  the inclusion `U.ι` to be a quasi-compact morphism (U retrocompact), which differs when S is
  not quasi-separated. Dense is in the topology of S.
- Finite and surjective are Mathlib's `IsFinite` and `Surjective` for morphisms of schemes.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace OMA.S_mo_178185

theorem main : ∀ (S : Scheme.{u}) (U : S.Opens),
    IsCompact (U : Set S) → Dense (U : Set S) →
    ∀ (X : Scheme.{u}) (f : X ⟶ U.toScheme), IsFinite f → AlgebraicGeometry.Surjective f →
      ∃ (Y : Scheme.{u}) (g : Y ⟶ S), IsFinite g ∧
        ∃ e : pullback g U.ι ≅ X, e.hom ≫ f = pullback.snd g U.ι := by
  sorry

end OMA.S_mo_178185
