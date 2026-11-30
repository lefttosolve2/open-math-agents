import A24Shape

/-! The compulsory squares for a = 24, from a finite product over at most 17 bases. -/
namespace Erdos1052.Fifth73
open Finset

def remTarget : ℚ := 2 / (anchors.prod fun q => abundanceTerm (anchorPower q))

theorem rem_abundance {n} (c : Case n) :
    ((remaining n).prod fun p => abundanceTerm (powerAt n p)) = remTarget := by
  have h := abundance_eq c.perfect
  change (n.primeFactors.prod fun p => abundanceTerm (powerAt n p)) = 2 at h
  rw [← Finset.prod_sdiff (f:=fun p => abundanceTerm (powerAt n p)) (anchors_subset c)] at h
  have fixed : (anchors.prod fun p => abundanceTerm (powerAt n p)) =
      (anchors.prod fun p => abundanceTerm (anchorPower p)) :=
    Finset.prod_congr rfl fun p hp => congrArg abundanceTerm (anchor_power c hp)
  rw [fixed] at h
  exact (eq_div_iff (by decide +kernel : (anchors.prod fun p => abundanceTerm (anchorPower p)) ≠ 0)).mpr h

theorem excluded17 {n} (c : Case n) : n.factorization 17 ≠ 2 := by
  intro e
  have mem : 17 ∈ n.primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff,e]; decide
  have m : 17 ∈ remaining n := Finset.mem_sdiff.mpr ⟨mem,by decide⟩
  have sub : ({17} : Finset ℕ) ⊆ remaining n := Finset.singleton_subset_iff.mpr m
  have ub : ({17} : Finset ℕ).prod (fun p => abundanceTerm (powerAt n p)) ≤
      (remaining n).prod (fun p => abundanceTerm (powerAt n p)) :=
    Finset.prod_le_prod_of_subset_of_one_le sub
      (fun p _ => zero_le_one.trans (term_one_le _)) (fun p _ _ => term_one_le _)
  rw [rem_abundance c,Finset.prod_singleton] at ub
  change abundanceTerm (17^n.factorization 17) ≤ remTarget at ub
  rw [e] at ub
  exact (by decide +kernel : ¬abundanceTerm (17^2) ≤ remTarget) ub

def squareWindow : Finset ℕ :=
  (Finset.range 402).filter (fun p => 17 ≤ p ∧ p%4=1 ∧ p ≠ 73 ∧ p.Prime)

def specialSquare (p : ℕ) : Bool := p%5 == 2 || p%5 == 3

def squareBound (O : Finset ℕ) (p : ℕ) : ℚ :=
  abundanceTerm (p^(if p ∈ O ∨ specialSquare p = true then 4 else 2))

private theorem squareBound_ge (O : Finset ℕ) (p : ℕ) : 1 ≤ squareBound O p :=
  term_one_le _

def squareEnvelope (O : Finset ℕ) : ℚ :=
  squareWindow.prod (squareBound O) * abundanceTerm (402^2)^17 * abundanceTerm (233^2)

private theorem exceptional_lower {p : ℕ} (hp : p.Prime) (h17 : 17 ≤ p) (h17' : p ≠ 17)
    (h4 : p%4=1) (hy : (p^2)%25=14) : 233 ≤ p := by
  by_contra! hl
  have chk : ∀ r : Fin 233, r.val.Prime → 17 ≤ r.val → r.val ≠ 17 → r.val%4=1 →
      (r.val^2)%25 ≠ 14 := by decide +kernel
  exact chk ⟨p,hl⟩ hp h17 h17' h4 hy

theorem square_envelope_bound {n} (c : Case n) (O : Finset ℕ)
    (absentSquare : ∀ p ∈ O, n.factorization p ≠ 2) : remTarget ≤ squareEnvelope O := by
  let T := remaining n
  let E := T.filter (fun p => n.factorization p = 2 ∧ specialSquare p = true)
  let base := fun p : ℕ => if p ∈ squareWindow then squareBound O p else 1
  let tail := abundanceTerm (402^2)
  let extra := abundanceTerm (233^2)
  let bonus := fun p : ℕ => if p ∈ E then extra else 1
  have oneB (p) : 1 ≤ base p := by dsimp [base]; split_ifs <;> first | apply squareBound_ge | rfl
  have oneV (p) : 1 ≤ bonus p := by dsimp [bonus]; split_ifs <;> first | apply term_one_le | rfl
  have ymod (p) (hp : p ∈ E) : powerAt n p % 5 = 4 := by
    obtain ⟨_,he,hs⟩ := Finset.mem_filter.mp hp
    have m : p%5 = 2 ∨ p%5 = 3 := by simpa [specialSquare] using hs
    rw [powerAt,he,sq,Nat.mul_mod]
    rcases m with hm | hm <;> rw [hm] <;> decide
  have oneE : E.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    by_contra different
    have sp := (Finset.mem_filter.mp hp).2.1
    have sq' := (Finset.mem_filter.mp hq).2.1
    have ep := ymod p hp
    have eq := ymod q hq
    exact no_two_suppliers c.perfect
      ((forced_core c.perfect c.binary c.fifth c.oddCount).2 5 (by decide))
      (by omega) (by omega) different
      (by change 5 ∣ 1 + powerAt n p; omega) (by change 5 ∣ 1 + powerAt n q; omega)
  have t1 : 1 ≤ tail := term_one_le _
  have e1 : 1 ≤ extra := term_one_le _
  have point (p) (hp : p ∈ T) :
      abundanceTerm (powerAt n p) ≤ base p * tail * bonus p := by
    obtain ⟨prime,even,mod4,g17⟩ := remaining_spec c hp
    have pos := factor_positive (Finset.mem_sdiff.mp hp).1
    obtain ⟨k,hk⟩ := even
    have e2 : 2 ≤ n.factorization p := by omega
    have sqUp := term_anti (pow_pos prime.pos 2) (Nat.pow_le_pow_right prime.pos e2)
    have bt := oneB p
    have bv := oneV p
    have both : 1 ≤ base p * tail := one_le_mul_of_one_le_of_one_le bt t1
    by_cases exc : p ∈ E
    · have he := (Finset.mem_filter.mp exc).2.1
      have residue := exceptional_residue c hp (ymod p exc)
      have not17 : p ≠ 17 := fun eq => excluded17 c (eq ▸ he)
      simp only [powerAt,he] at residue
      have big := exceptional_lower prime g17 not17 mod4 residue
      have bounded := sqUp.trans (term_anti (by decide : 0 < 233^2) (Nat.pow_le_pow_left big 2))
      apply bounded.trans
      dsimp [bonus]
      rw [if_pos exc]
      exact le_mul_of_one_le_left (zero_le_one.trans e1) both
    by_cases win : p ∈ squareWindow
    · have bef : abundanceTerm (powerAt n p) ≤ squareBound O p := by
        unfold squareBound
        split_ifs with special
        · have ne2 : n.factorization p ≠ 2 := by
            rcases special with hm | hs
            · exact absentSquare p hm
            · exact fun he => exc (Finset.mem_filter.mpr ⟨hp,he,hs⟩)
          exact term_anti (pow_pos prime.pos 4) (Nat.pow_le_pow_right prime.pos (show 4 ≤ n.factorization p by omega))
        · exact sqUp
      have till : base p ≤ base p * tail := le_mul_of_one_le_right (zero_le_one.trans bt) t1
      exact bef.trans ((by simpa [base,win] using till : squareBound O p ≤ base p * tail).trans
        (le_mul_of_one_le_right (zero_le_one.trans both) bv))
    · have not73 : p ≠ 73 := by
        rintro rfl
        exact (Finset.mem_sdiff.mp hp).2 (by decide)
      have big : 402 ≤ p := by
        by_contra! hl
        exact win (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl,g17,mod4,not73,prime⟩)
      exact sqUp.trans ((term_anti (by decide : 0<402^2) (Nat.pow_le_pow_left big 2)).trans
        ((le_mul_of_one_le_left (zero_le_one.trans t1) bt).trans
        (le_mul_of_one_le_right (zero_le_one.trans both) bv)))
  have wb : T.prod base ≤ squareWindow.prod (squareBound O) := by
    change (∏ p ∈ T, if p ∈ squareWindow then squareBound O p else 1) ≤ _
    rw [← Finset.prod_filter]
    exact Finset.prod_le_prod_of_subset_of_one_le (fun _ hp => (Finset.mem_filter.mp hp).2)
      (fun p _ => zero_le_one.trans (squareBound_ge O p)) (fun p _ _ => squareBound_ge O p)
  have vp : T.prod bonus = extra ^ E.card := by
    change (∏ p ∈ T, if p ∈ E then extra else 1) = _
    rw [← Finset.prod_filter]
    have cut : T.filter (· ∈ E) = E := by
      ext p; simp only [Finset.mem_filter]; exact ⟨And.right, fun hp => ⟨(Finset.mem_filter.mp hp).1,hp⟩⟩
    rw [cut,Finset.prod_const]
  rw [← rem_abundance c]
  calc
    _ ≤ ∏ p ∈ T, base p * tail * bonus p :=
      Finset.prod_le_prod (fun p _ => zero_le_one.trans (term_one_le _)) point
    _ = T.prod base * tail^17 * extra^E.card := by
      rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,vp,remaining_card c]
    _ ≤ _ := by
      have eUp := pow_le_pow_right₀ e1 oneE
      rw [pow_one] at eUp
      exact mul_le_mul (mul_le_mul_of_nonneg_right wb (pow_nonneg (zero_le_one.trans t1) _)) eUp
        (pow_nonneg (zero_le_one.trans e1) _)
        (mul_nonneg (Finset.prod_nonneg fun p _ => zero_le_one.trans (squareBound_ge O p))
          (pow_nonneg (zero_le_one.trans t1) _))

theorem compulsory_squares {n} (c : Case n) :
    n.factorization 29 = 2 ∧ (n.factorization 41 = 2 ∨ n.factorization 61 = 2) := by
  constructor
  · by_contra ne
    have absentSquare : ∀ p ∈ ({17,29} : Finset ℕ), n.factorization p ≠ 2 := by
      intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact excluded17 c
      · exact ne
    exact (by decide +kernel : ¬remTarget ≤ squareEnvelope {17,29}) (square_envelope_bound c _ absentSquare)
  · by_contra no
    have absentSquare : ∀ p ∈ ({17,41,61} : Finset ℕ), n.factorization p ≠ 2 := by
      intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact excluded17 c
      · exact fun he => no (Or.inl he)
      · exact fun he => no (Or.inr he)
    exact (by decide +kernel : ¬remTarget ≤ squareEnvelope {17,41,61}) (square_envelope_bound c _ absentSquare)

end Erdos1052.Fifth73
