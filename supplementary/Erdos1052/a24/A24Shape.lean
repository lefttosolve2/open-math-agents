import A24Core

/-! The remaining square components after the five first powers are fixed. -/
namespace Erdos1052.Fifth73
open Finset

structure Case (n : ℕ) : Prop where
  perfect : IsUnitaryPerfect n
  binary : n.factorization 2 = 24
  fifth : n.factorization 73 = 1
  oddCount : (oddBases n).card = 5

def anchors : Finset ℕ := insert 2 corePrimes
def remaining (n : ℕ) := n.primeFactors \ anchors
def powerAt (n p : ℕ) := p ^ n.factorization p

private theorem exact_one {n p : ℕ} (c : Case n) (hp : p ∈ corePrimes) :
    n.factorization p = 1 := (forced_core c.perfect c.binary c.fifth c.oddCount).2 p hp

theorem anchors_subset {n : ℕ} (c : Case n) : anchors ⊆ n.primeFactors := by
  intro p hp
  rw [← Nat.support_factorization,Finsupp.mem_support_iff]
  obtain rfl | hp := Finset.mem_insert.mp hp
  · rw [c.binary]; decide
  · rw [exact_one c hp]; decide

theorem remaining_spec {n p : ℕ} (c : Case n) (hp : p ∈ remaining n) :
    p.Prime ∧ Even (n.factorization p) ∧ p%4=1 ∧ 17 ≤ p := by
  obtain ⟨hd,hout⟩ := Finset.mem_sdiff.mp hp
  have h2 : p ≠ 2 := by rintro rfl; exact hout (Finset.mem_insert_self _ _)
  have hcore : p ∉ corePrimes := fun h => hout (Finset.mem_insert_of_mem h)
  exact ⟨Nat.prime_of_mem_primeFactors hd,
    remaining_square_bases c.perfect c.binary c.fifth c.oddCount hd h2 hcore⟩

theorem support_card {n : ℕ} (c : Case n) : n.primeFactors.card = 23 := by
  apply cardinal_at_24 c.perfect c.binary (exact_one c (by decide)) (exact_one c (by decide))
  intro p hp p2 p3 p7
  by_cases hcore : p ∈ corePrimes
  · right
    have numeric : ∀ r ∈ corePrimes, r ≠ 3 → r ≠ 7 → r % 4 = 1 := by decide
    exact numeric p hcore p3 p7
  · left
    exact (remaining_square_bases c.perfect c.binary c.fifth c.oddCount hp p2 hcore).1

theorem remaining_card {n : ℕ} (c : Case n) : (remaining n).card = 17 := by
  rw [remaining,Finset.card_sdiff_of_subset (anchors_subset c), support_card c]
  decide

def anchorPower (p : ℕ) := if p=2 then 2^24 else p

theorem anchor_power {n p : ℕ} (c : Case n) (hp : p ∈ anchors) :
    powerAt n p = anchorPower p := by
  by_cases h : p = 2
  · subst p; simp [powerAt,anchorPower,c.binary]
  · have hm : p ∈ corePrimes := (Finset.mem_insert.mp hp).resolve_left h
    simp [powerAt,anchorPower,h,exact_one c hm]

def denCore : ℕ := 2^24*3*5*7*13*73
def numCore : ℕ := (1+2^24)*4*6*8*14*74

theorem residual_products {n : ℕ} (c : Case n) :
    n = denCore * (remaining n).prod (powerAt n) ∧
    2*n = numCore * (remaining n).prod (fun p => 1 + powerAt n p) := by
  have h1 : anchors.prod (powerAt n) = denCore := by
    calc
      _ = anchors.prod anchorPower := Finset.prod_congr rfl fun _ hp => anchor_power c hp
      _ = _ := by decide +kernel
  have h2 : (anchors.prod fun p => 1 + powerAt n p) = numCore := by
    calc
      _ = anchors.prod (fun p => 1 + anchorPower p) :=
        Finset.prod_congr rfl fun _ hp => congrArg (1+·) (anchor_power c hp)
      _ = _ := by decide +kernel
  have den := Finset.prod_sdiff (f := powerAt n) (anchors_subset c)
  have num := Finset.prod_sdiff (f := fun p => 1+powerAt n p) (anchors_subset c)
  constructor
  · calc
      n = n.primeFactors.prod (powerAt n) := Nat.prod_primeFactors_pow_factorization c.perfect.2.ne'
      _ = _ := by rw [← den,h1,mul_comm]; rfl
  · calc
      2*n = n.primeFactors.prod (fun p => 1+powerAt n p) := (unitaryProduct n c.perfect).2.symm
      _ = _ := by rw [← num,h2,mul_comm]; rfl

theorem remaining_identity {n : ℕ} (c : Case n) :
    2*denCore*(remaining n).prod (powerAt n) =
    numCore*(remaining n).prod (fun p => 1+powerAt n p) := by
  obtain ⟨h1,h2⟩ := residual_products c
  calc
    _ = 2*n := by rw [mul_assoc,← h1]
    _ = _ := h2

private theorem square_residue {n p : ℕ} (c : Case n) (hp : p ∈ remaining n) :
    powerAt n p % 5 = 1 ∨ powerAt n p % 5 = 4 := by
  obtain ⟨prime,⟨k,hk⟩,_,ge⟩ := remaining_spec c hp
  have hn : ¬5 ∣ p := by
    intro hd
    have := ((Nat.dvd_prime prime).mp hd)
    omega
  have hp5 : ¬5 ∣ p^k := fun hd => hn ((by decide : Nat.Prime 5).dvd_of_dvd_pow hd)
  have ne : p^k % 5 ≠ 0 := by simpa only [Nat.dvd_iff_mod_eq_zero] using hp5
  have check : ∀ i : Fin 5, i.val ≠ 0 → (i.val*i.val)%5=1 ∨ (i.val*i.val)%5=4 := by decide
  unfold powerAt
  rw [hk,pow_add,Nat.mul_mod]
  exact check ⟨_,Nat.mod_lt _ (by decide)⟩ ne

private theorem mod_product {r n : ℕ} (T : Finset ℕ) (f : ℕ → ℕ)
    (all : ∀ p ∈ T, f p ≡ r [MOD n]) : T.prod f ≡ r^T.card [MOD n] := by
  induction T using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.card_empty, pow_zero]; rfl
  | @insert p t hp ih =>
    rw [Finset.prod_insert hp, Finset.card_insert_of_notMem hp, pow_succ']
    exact (all p (by simp)).mul (ih (fun q hq => all q (by simp [hq])))

/-- The unique remaining component that supplies 5 must be 14 modulo 25. -/
theorem exceptional_residue {n p : ℕ} (c : Case n) (hp : p ∈ remaining n)
    (exception : powerAt n p % 5 = 4) : powerAt n p % 25 = 14 := by
  let T := (remaining n).erase p
  have other (q) (hq : q ∈ T) : powerAt n q % 5 = 1 := by
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hq
    refine (square_residue c hm).resolve_right ?_
    intro bad
    have expPos (r) (hr : r ∈ remaining n) := factor_positive (Finset.mem_sdiff.mp hr).1
    exact no_two_suppliers c.perfect (exact_one c (by decide))
      (Nat.ne_of_gt (expPos q hm)) (Nat.ne_of_gt (expPos p hp)) hne
      (by change 5 ∣ 1 + powerAt n q; omega) (by change 5 ∣ 1 + powerAt n p; omega)
  have cardT : T.card = 16 := by rw [Finset.card_erase_of_mem hp, remaining_card c]
  have dT := mod_product (r:=1) (n:=5) T (powerAt n) (fun q hq => other q hq)
  have uT := mod_product (r:=2) (n:=5) T (fun r => 1+powerAt n r) (fun q hq => by
    change (1+powerAt n q)%5 = 2
    have := other q hq
    omega)
  rw [cardT] at uT
  change (T.prod (fun r => 1+powerAt n r)) % 5 = 1 at uT
  rw [one_pow] at dT
  change (T.prod (powerAt n)) % 5 = 1 at dT
  have eq := remaining_identity c
  rw [← Finset.prod_erase_mul _ _ hp, ← Finset.prod_erase_mul _ (fun r => 1+powerAt n r) hp] at eq
  let y := powerAt n p
  have h5 : 5 ∣ 1+y := by dsimp [y]; omega
  obtain ⟨z,hz⟩ := h5
  change 2*denCore*(T.prod (powerAt n)*y) =
    numCore*(T.prod (fun r => 1+powerAt n r)*(1+y)) at eq
  rw [hz] at eq
  have d : 2*denCore = 5*668706275328 := by decide
  rw [d] at eq
  have eq' : 668706275328 * (T.prod (powerAt n)*y) =
      numCore*(T.prod (fun r => 1+powerAt n r)*z) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5)
    calc
      _ = (5*668706275328)*(T.prod (powerAt n)*y) := by ring
      _ = _ := eq
      _ = _ := by ring
  have hden : (668706275328 : ℕ) ≡ 3 [MOD 5] := by decide
  have hnum : numCore ≡ 4 [MOD 5] := by decide
  have dl : (T.prod (powerAt n)) ≡ 1 [MOD 5] := dT
  have ul : (T.prod (fun r => 1+powerAt n r)) ≡ 1 [MOD 5] := uT
  have yl : y ≡ 4 [MOD 5] := exception
  have left := hden.mul (dl.mul yl)
  have right := hnum.mul (ul.mul (show z ≡ z%5 [MOD 5] by exact (Nat.mod_modEq _ _).symm))
  rw [eq'] at left
  have hh := left.symm.trans right
  change 2 = (4*(1*(z%5)))%5 at hh
  have hz3 : z%5 = 3 := (by decide : ∀ i : Fin 5, 2 = (4*(1*i.val))%5 → i.val=3)
    ⟨_,Nat.mod_lt _ (by decide)⟩ hh
  change y%25 = 14
  omega

end Erdos1052.Fifth73
