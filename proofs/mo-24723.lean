import OMAStatements.S_mo_24723
import Mathlib.Logic.Function.Basic

open OMA.S_mo_24723

namespace OMA.P_mo_24723

variable {M : ℕ → Type} [∀ i, Monoid (M i)] {P : Type}
variable {A : Actions M} {B : M 0 → P → P}

theorem identify : LocalLaws A B ↔ Represented A B := by
  constructor
  · intro L
    let F (i : ℕ) : M (i+1) →* Monoid.End (M i) :=
      { toFun := fun a => { toFun := A i a, map_one' := L.mapOne i a,
                            map_mul' := L.mapMul i a }
        map_one' := MonoidHom.ext (L.actOne i)
        map_mul' := fun a b => MonoidHom.ext (L.actMul i a b) }
    let G : M 0 →* Function.End P :=
      { toFun := B
        map_one' := funext L.baseOne
        map_mul' := fun a b => funext (L.baseMul a b) }
    exact ⟨F, G, rfl, rfl⟩
  · rintro ⟨F, G, rfl, rfl⟩
    refine ⟨?_, fun i a => map_one (F i a), ?_, fun i a => map_mul (F i a), ?_, ?_⟩
    · intro i x
      rw [map_one]
      rfl
    · intro i a b x
      rw [map_mul]
      rfl
    · intro p
      rw [map_one]
      rfl
    · intro a b p
      rw [map_mul]
      rfl

theorem assemble (L : LocalLaws A B) (C : Compatible A B) : ProductLaws A B where
  left x := by funext i; simp [combine, neutral, L.actOne]
  right x := by funext i; simp [combine, neutral, L.mapOne]
  assoc x y z := by
    funext i
    simp only [combine, L.actMul, C.higher, L.mapMul, mul_assoc]
  identity := L.baseOne
  compose x y p := by simp only [combine, L.baseMul, C.bottom]

/-- Probe the product on elements supported on just one level. -/
def single (M : ℕ → Type) [∀ i, Monoid (M i)] (i : ℕ) (a : M i) :=
  Function.update (neutral M) i a

theorem recover (G : ProductLaws A B) : LocalLaws A B ∧ Compatible A B := by
  have u : ∀ i x, A i 1 x = x := by
    intro i x
    simpa [combine, single, neutral] using congrFun (G.left (single M i x)) i
  have v : ∀ i a, A i a 1 = 1 := by
    intro i a
    simpa [combine, single, neutral] using congrFun (G.right (single M (i+1) a)) i
  refine ⟨⟨u, v, ?_, ?_, G.identity, ?_⟩, ⟨?_, ?_⟩⟩
  · intro i a b x
    simpa [combine, single, neutral, u, v] using congrFun
      (G.assoc (single M (i+1) a) (single M (i+1) b) (single M i x)) i
  · intro i a x y
    symm
    simpa [combine, single, neutral, u, v] using congrFun
      (G.assoc (single M (i+1) a) (single M i x) (single M i y)) i
  · intro a b p
    simpa [combine, single, neutral, u] using G.compose (single M 0 a) (single M 0 b) p
  · intro i h a x
    simpa [combine, single, neutral, u, v] using congrFun
      (G.assoc (single M (i+2) h) (single M (i+1) a) (single M i x)) i
  · intro h a p
    have e : ∀ q, B 1 q = q := G.identity
    simpa [combine, single, neutral, e] using G.compose (single M 1 h) (single M 0 a) p

theorem collapse (G : ProductLaws A B) (F : Faithful A B) (i : ℕ) :
    Subsingleton (M (i+1)) := by
  obtain ⟨_, C⟩ := recover G
  have triv : ∀ (j : ℕ) a x, A j a x = x := by
    intro j a x
    cases j with
    | zero => exact F.bottom (funext (C.bottom a x))
    | succ j => exact F.higher j (funext (C.higher j a x))
  exact ⟨fun a b => F.higher i (funext fun x => (triv i a x).trans (triv i b x).symm)⟩

theorem expAction (a b x : ℕ) : x^(a*b) = (x^b)^a := by
  rw [Nat.mul_comm a, pow_mul]

end OMA.P_mo_24723

open OMA.P_mo_24723

theorem OMA.solution : type_of% @OMA.S_mo_24723.main := by
  refine ⟨fun M _ P A B => ⟨identify, ⟨recover, fun h => assemble h.1 h.2⟩, collapse⟩, ?_, ?_⟩
  · refine ⟨fun _ a x => x^a, fun a p => p^a, ?_, ?_⟩
    · exact ⟨fun _ x => pow_one x, fun _ a => one_pow a, fun _ => expAction,
        fun _ a x y => mul_pow x y a, pow_one, expAction⟩
    · intro G
      have bad : (2 : ℕ)^(2^2 : ℕ) = 2^2 := (recover G).2.bottom 2 2 2
      exact (by decide : (2 : ℕ)^(2^2 : ℕ) ≠ 2^2) bad
  · refine ⟨fun _ a x => (x.1, x.2^a.1), fun a p => p^a.1, assemble ?_ ?_,
      fun _ => ⟨(2,1), (1,2), by change ((1,4) : ℕ × ℕ) ≠ (1,2); decide⟩, (2,1), 2, by decide⟩
    · refine ⟨?_, ?_, ?_, ?_, pow_one, fun a b => expAction a.1 b.1⟩
      · exact fun _ x => Prod.ext rfl (pow_one x.2)
      · exact fun _ a => Prod.ext rfl (one_pow a.1)
      · exact fun _ a b x => Prod.ext rfl (expAction a.1 b.1 x.2)
      · exact fun _ a x y => Prod.ext rfl (mul_pow x.2 y.2 a.1)
    · exact ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
