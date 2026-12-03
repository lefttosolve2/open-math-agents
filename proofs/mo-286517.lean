import OMAStatements.S_mo_286517
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
namespace D8Cubic
open scoped CharTwo
variable {K : Type*} [Field K] [CharP K 2]
lemma cubic_identity (a b c : K) :
    a^3 + b^3 + c^3 + (a+b+c)^3 = (a+b)*(a+c)*(b+c) := by
  ring_nf
  simp
lemma no_four (a b c d : K) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : a+b+c+d=0) : a^3+b^3+c^3+d^3 ≠ 0 := by
  intro hs
  have hd : d=a+b+c := (CharTwo.add_eq_zero.mp (by simpa [add_comm] using h))
  have hp : (a+b)*(a+c)*(b+c)=0 := by rw [← cubic_identity, ← hd]; exact hs
  have hab' : a+b ≠ 0 := fun he => hab (CharTwo.add_eq_zero.mp he)
  have hac' : a+c ≠ 0 := fun he => hac (CharTwo.add_eq_zero.mp he)
  have hbc' : b+c ≠ 0 := fun he => hbc (CharTwo.add_eq_zero.mp he)
  exact mul_ne_zero (mul_ne_zero hab' hac') hbc' hp
lemma whole : ∀ k : ℕ, k ≠ 0 →
      Module.finrank (ZMod 2) (GaloisField 2 k × GaloisField 2 k) = 2 * k ∧
      ∃ S : Finset (GaloisField 2 k × GaloisField 2 k), S.card = 2 ^ k - 1 ∧
        ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
          a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → a + b + c + d ≠ 0 := by
  classical
  intro k hk
  letI : Fintype (GaloisField 2 k) := Fintype.ofFinite _
  let graph : GaloisField 2 k → GaloisField 2 k × GaloisField 2 k := fun x => (x,x^3)
  have hg : Function.Injective graph := fun x y h => congrArg Prod.fst h
  constructor
  · rw [Module.finrank_prod, GaloisField.finrank 2 hk]
    omega
  refine ⟨(Finset.univ.erase 0).image graph, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hg, Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_univ, ← Nat.card_eq_fintype_card, GaloisField.card 2 k hk]
  · intro a ha b hb c hc d hd hab hac had hbc hbd hcd hzero
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hd
    have hfirst : x+y+z+w=0 := congrArg Prod.fst hzero
    have hsecond : x^3+y^3+z^3+w^3=0 := congrArg Prod.snd hzero
    apply no_four x y z w ?_ ?_ ?_ hfirst hsecond
    · intro h; exact hab (congrArg graph h)
    · intro h; exact hac (congrArg graph h)
    · intro h; exact hbc (congrArg graph h)
end D8Cubic

theorem OMA.solution : type_of% @OMA.S_mo_286517.main := D8Cubic.whole
