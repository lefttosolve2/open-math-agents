import OMAStatements.S_mo_499500
import Mathlib

open Polynomial OMA.S_mo_499500

namespace OMA.H499500

def polys : Formula → List (Polynomial ℤ)
  | .falsum => []
  | .vanishes p => [p]
  | .implies l r => polys l ++ polys r
  | .forallX b => polys b

noncomputable def chain : ℕ → Formula
  | 0 => .falsum
  | (n+1) => .implies (.implies (.vanishes (X - C (n : ℤ))) .falsum) (chain n)

lemma chain_holds {R : Type} [Ring R] (n : ℕ) (x : R) :
    (chain n).Holds x ↔ ∃ k < n, x = (k : R) := by
  induction n with
  | zero => simp [chain, Formula.Holds]
  | succ n ih =>
    simp only [chain, Formula.Holds, ih]
    have h1 : (X - C (n : ℤ)).eval₂ (Int.castRingHom R) x = x - n := by
      simp [eval₂_sub]
    rw [h1]
    constructor
    · intro h
      by_cases hx : x = n
      · exact ⟨n, Nat.lt_succ_self n, hx⟩
      · obtain ⟨k, hk, hk'⟩ := h (fun h0 => hx (sub_eq_zero.mp h0))
        exact ⟨k, Nat.lt_succ_of_lt hk, hk'⟩
    · rintro ⟨k, hk, rfl⟩ h
      have : k ≠ n := by
        rintro rfl
        exact h (sub_self _)
      exact ⟨k, by omega, rfl⟩

lemma transfer {R R' : Type} [Ring R] [Ring R'] (F : List (Polynomial ℤ))
    (h1 : ∀ x : R, ∃ x' : R', ∀ f ∈ F,
      (f.eval₂ (Int.castRingHom R) x = 0 ↔ f.eval₂ (Int.castRingHom R') x' = 0))
    (h2 : ∀ x' : R', ∃ x : R, ∀ f ∈ F,
      (f.eval₂ (Int.castRingHom R) x = 0 ↔ f.eval₂ (Int.castRingHom R') x' = 0))
    (φ : Formula) (hφ : ∀ f ∈ polys φ, f ∈ F) (x : R) (x' : R')
    (hx : ∀ f ∈ F,
      (f.eval₂ (Int.castRingHom R) x = 0 ↔ f.eval₂ (Int.castRingHom R') x' = 0)) :
    (φ.Holds x ↔ φ.Holds x') := by
  induction φ generalizing x x' with
  | falsum => simp [Formula.Holds]
  | vanishes p =>
    simp only [Formula.Holds]
    exact hx p (hφ p (by simp [polys]))
  | implies l r ihl ihr =>
    simp only [Formula.Holds]
    rw [ihl (fun f hf => hφ f (by simp [polys, hf])) x x' hx,
      ihr (fun f hf => hφ f (by simp [polys, hf])) x x' hx]
  | forallX b ih =>
    simp only [Formula.Holds]
    have hb : ∀ f ∈ polys b, f ∈ F := fun f hf => hφ f (by simpa [polys] using hf)
    constructor
    · intro h y'
      obtain ⟨y, hy⟩ := h2 y'
      exact (ih hb y y' hy).mp (h y)
    · intro h y
      obtain ⟨y', hy⟩ := h1 y
      exact (ih hb y y' hy).mpr (h y')

lemma taylor {S : Type} [Ring S] (N : S) (hN : N * N = 0) (c : ℤ) (f : Polynomial ℤ) :
    f.eval₂ (Int.castRingHom S) ((c : S) + N) =
      ((f.eval c : ℤ) : S) + ((f.derivative.eval c : ℤ) : S) * N := by
  have hc : N * (c : S) = (c : S) * N := (Int.cast_commute c N).eq.symm
  have key : ∀ g : Polynomial ℤ,
      g.eval₂ (Int.castRingHom S) ((c : S) + N) =
        ((g.eval c : ℤ) : S) + ((g.derivative.eval c : ℤ) : S) * N →
      (g * X).eval₂ (Int.castRingHom S) ((c : S) + N) =
        (((g * X).eval c : ℤ) : S) + (((g * X).derivative.eval c : ℤ) : S) * N := by
    intro g hg
    rw [eval₂_mul_X, hg]
    simp only [derivative_mul, derivative_X, mul_one, eval_add, eval_mul, eval_X, Int.cast_add,
      Int.cast_mul]
    rw [add_mul, mul_add, mul_add, mul_assoc _ N (c : S), hc, mul_assoc _ N N, hN, mul_zero,
      add_zero, add_mul, mul_assoc]
    abel
  induction f using Polynomial.induction_on with
  | C a => rw [eval₂_C, eval_C, derivative_C]; simp
  | add p q hp hq =>
    simp only [eval₂_add, hp, hq, derivative_add, eval_add, Int.cast_add, add_mul]
    abel
  | monomial n a h =>
    have := key _ h
    rwa [pow_succ, ← mul_assoc]

lemma exists_good {α : Type*} (bad : α → ℕ → Prop) (F : List α)
    (h1 : ∀ f ∈ F, ∀ d1 d2, bad f d1 → bad f d2 → d1 = d2) (S : Finset ℕ)
    (hS : F.length < S.card) : ∃ d ∈ S, ∀ f ∈ F, ¬ bad f d := by
  induction F generalizing S with
  | nil =>
    obtain ⟨d, hd⟩ := Finset.card_pos.mp (by simpa using hS)
    exact ⟨d, hd, by simp⟩
  | cons f F ih =>
    have ih' := ih (fun g hg => h1 g (List.mem_cons_of_mem _ hg))
    have hS' : F.length + 1 < S.card := by simpa using hS
    by_cases hex : ∃ d0 ∈ S, bad f d0
    · obtain ⟨d0, hd0, hb0⟩ := hex
      obtain ⟨d, hd, hgood⟩ := ih' (S.erase d0) (by
        rw [Finset.card_erase_of_mem hd0]; omega)
      refine ⟨d, Finset.mem_of_mem_erase hd, ?_⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · intro hb
        exact (Finset.ne_of_mem_erase hd) (h1 g List.mem_cons_self d d0 hb hb0)
      · exact hgood g hg
    · obtain ⟨d, hd, hgood⟩ := ih' S (by omega)
      refine ⟨d, hd, ?_⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact fun hb => hex ⟨d, hd, hb⟩
      · exact hgood g hg

lemma bad_unique (l : ℕ) (hl : l.Prime) (m m' : ℤ) (d1 d2 : ℕ) (hd1 : d1 < l) (hd2 : d2 < l)
    (h1 : ¬ (((l ^ 2 : ℕ) : ℤ) ∣ m + m' * (l * d1) ↔ (((l ^ 2 : ℕ) : ℤ) ∣ m ∧ (l : ℤ) ∣ m')))
    (h2 : ¬ (((l ^ 2 : ℕ) : ℤ) ∣ m + m' * (l * d2) ↔ (((l ^ 2 : ℕ) : ℤ) ∣ m ∧ (l : ℤ) ∣ m'))) :
    d1 = d2 := by
  by_cases hm : (l : ℤ) ∣ m'
  · exfalso
    apply h1
    have : ((l ^ 2 : ℕ) : ℤ) ∣ m' * (l * d1) := by
      obtain ⟨k, rfl⟩ := hm
      exact ⟨k * d1, by push_cast; ring⟩
    rw [Int.dvd_add_left this]
    simp [hm]
  · have e1 : ((l ^ 2 : ℕ) : ℤ) ∣ m + m' * (l * d1) := by
      by_contra h
      exact h1 ⟨fun h' => absurd h' h, fun h' => absurd h'.2 hm⟩
    have e2 : ((l ^ 2 : ℕ) : ℤ) ∣ m + m' * (l * d2) := by
      by_contra h
      exact h2 ⟨fun h' => absurd h' h, fun h' => absurd h'.2 hm⟩
    have e3 : ((l ^ 2 : ℕ) : ℤ) ∣ (l : ℤ) * (m' * ((d1 : ℤ) - d2)) := by
      have := Int.dvd_sub e1 e2
      have e : m + m' * (l * d1) - (m + m' * (l * d2)) = (l : ℤ) * (m' * ((d1 : ℤ) - d2)) := by
        ring
      rwa [e] at this
    have hl0 : (l : ℤ) ≠ 0 := by exact_mod_cast hl.ne_zero
    have e4 : (l : ℤ) ∣ m' * ((d1 : ℤ) - d2) := by
      have : (l : ℤ) * l ∣ (l : ℤ) * (m' * ((d1 : ℤ) - d2)) := by
        have h := e3
        push_cast at h
        rwa [pow_two] at h
      exact (mul_dvd_mul_iff_left hl0).mp this
    have e5 : (l : ℤ) ∣ (d1 : ℤ) - d2 :=
      ((Nat.prime_iff_prime_int.mp hl).dvd_or_dvd e4).resolve_left hm
    have e6 : (d1 : ℤ) - d2 = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd e5
      rw [abs_lt]
      constructor <;> omega
    omega

abbrev Q (l : ℕ) := QuaternionAlgebra (ZMod l) 0 0 0

def S (l : ℕ) : Subring (ZMod (l ^ 2) × Q l) where
  carrier := {x | x.2.re = ZMod.castHom (dvd_pow_self l two_ne_zero) (ZMod l) x.1}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    simp [ha, hb]
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    simp [ha, hb]
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    simp [ha]

lemma mem_S (l : ℕ) (x : ZMod (l ^ 2) × Q l) :
    x ∈ S l ↔ x.2.re = ZMod.castHom (dvd_pow_self l two_ne_zero) (ZMod l) x.1 := Iff.rfl

lemma noncomm (l : ℕ) (hl : 3 ≤ l) : ¬ ∀ x y : S l, x * y = y * x := by
  intro h
  have h1 := h ⟨(0, ⟨0, 1, 0, 0⟩), by simp [mem_S]⟩ ⟨(0, ⟨0, 0, 1, 0⟩), by simp [mem_S]⟩
  have h2 := congrArg (fun z : S l => z.val.2.imK) h1
  simp at h2
  have h3 : ((2 : ℕ) : ZMod l) = 0 := by
    push_cast
    linear_combination h2
  have h4 := (ZMod.natCast_eq_zero_iff 2 l).mp h3
  have := Nat.le_of_dvd (by norm_num) h4
  omega

lemma zero_test (l : ℕ) [Fact l.Prime] (N : S l) (h1 : N.val.1 = 0) (h2 : N.val.2.re = 0)
    (m m' : ℤ) :
    ((m : S l) + (m' : S l) * N = 0) ↔
      ((l ^ 2 : ℕ) : ℤ) ∣ m ∧ ((l : ℤ) ∣ m' ∨ N = 0) := by
  have hN0 : N = 0 ↔ (N.val.2.imI = 0 ∧ N.val.2.imJ = 0 ∧ N.val.2.imK = 0) := by
    rw [← Subtype.coe_inj, Prod.ext_iff, QuaternionAlgebra.ext_iff]
    simp [h1, h2]
  have hm : (m : ZMod (l ^ 2)) = 0 → (m : ZMod l) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun h => dvd_trans ⟨l, by push_cast; ring⟩ h
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd m (l ^ 2), ← ZMod.intCast_zmod_eq_zero_iff_dvd m' l, hN0,
    ← Subtype.coe_inj, Prod.ext_iff, QuaternionAlgebra.ext_iff]
  simp [h1, h2]
  intro h0
  have h0' := hm h0
  tauto

lemma match1 (l : ℕ) [Fact l.Prime] (c : ℤ) (f : Polynomial ℤ) :
    (f.eval₂ (Int.castRingHom (ZMod (l ^ 2))) (c : ZMod (l ^ 2)) = 0 ↔
      f.eval₂ (Int.castRingHom (S l)) (c : S l) = 0) := by
  have e1 := taylor (0 : ZMod (l ^ 2)) (mul_zero 0) c f
  have e2 := taylor (0 : S l) (mul_zero 0) c f
  simp only [add_zero, mul_zero] at e1 e2
  rw [e1, e2, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have := zero_test l 0 rfl rfl (f.eval c) 0
  simpa using this.symm

lemma match2 (l : ℕ) [Fact l.Prime] (F : List (Polynomial ℤ)) (hF : F.length < l) (x' : S l) :
    ∃ x : ZMod (l ^ 2), ∀ f ∈ F,
      (f.eval₂ (Int.castRingHom (ZMod (l ^ 2))) x = 0 ↔
        f.eval₂ (Int.castRingHom (S l)) x' = 0) := by
  have hl : l.Prime := Fact.out
  obtain ⟨c, hc⟩ := ZMod.intCast_surjective x'.val.1
  obtain ⟨N, hN⟩ : ∃ N : S l, N = x' - (c : S l) := ⟨_, rfl⟩
  have hx' : x' = (c : S l) + N := by rw [hN]; abel
  have hN1 : N.val.1 = 0 := by simp [hN, hc]
  have hN2 : N.val.2.re = 0 := by
    have hmem := (mem_S l x'.val).mp x'.2
    simp [hN, hmem, ← hc]
  have hNN : N * N = 0 := by
    rw [← Subtype.coe_inj, Prod.ext_iff, QuaternionAlgebra.ext_iff]
    simp [hN1, hN2]
    ring
  obtain ⟨d, hd⟩ : ∃ d : ℕ, ∀ f ∈ F,
      (((l ^ 2 : ℕ) : ℤ) ∣ f.eval c + f.derivative.eval c * (l * d) ↔
        (((l ^ 2 : ℕ) : ℤ) ∣ f.eval c ∧ ((l : ℤ) ∣ f.derivative.eval c ∨ N = 0))) := by
    by_cases hN0 : N = 0
    · exact ⟨0, by simp [hN0]⟩
    · obtain ⟨d, hdl, hd⟩ := exists_good
        (fun (f : Polynomial ℤ) d => d < l ∧
          ¬ (((l ^ 2 : ℕ) : ℤ) ∣ f.eval c + f.derivative.eval c * (l * d) ↔
            (((l ^ 2 : ℕ) : ℤ) ∣ f.eval c ∧ (l : ℤ) ∣ f.derivative.eval c))) F
        (fun f _ d1 d2 h1 h2 => bad_unique l hl _ _ d1 d2 h1.1 h2.1 h1.2 h2.2)
        (Finset.range l) (by simpa using hF)
      refine ⟨d, fun f hf => ?_⟩
      have hgood := hd f hf
      simp only [hN0, or_false]
      by_contra hcon
      exact hgood ⟨Finset.mem_range.mp hdl, hcon⟩
  refine ⟨((c + l * d : ℤ) : ZMod (l ^ 2)), fun f hf => ?_⟩
  have e1 : f.eval₂ (Int.castRingHom (ZMod (l ^ 2))) ((c + l * d : ℤ) : ZMod (l ^ 2)) =
      ((f.eval c + f.derivative.eval c * (l * d) : ℤ) : ZMod (l ^ 2)) := by
    have hsq : ((l * d : ℤ) : ZMod (l ^ 2)) * ((l * d : ℤ) : ZMod (l ^ 2)) = 0 := by
      rw [← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨d * d, by push_cast; ring⟩
    have := taylor ((l * d : ℤ) : ZMod (l ^ 2)) hsq c f
    rw [Int.cast_add, this]
    push_cast
    ring
  rw [e1, hx', taylor N hNN c f, zero_test l N hN1 hN2, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact hd f hf

end OMA.H499500

open OMA.H499500

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499500.main) := by
  rintro ⟨p, hp, hmax⟩
  obtain ⟨l, hl, hprime⟩ := Nat.exists_infinite_primes ((polys p.val).length + 3)
  have : Fact l.Prime := ⟨hprime⟩
  have hq : ForcesCommutativity ⟨.forallX (chain (l ^ 2)), trivial⟩ := by
    intro R _ h x y
    obtain ⟨k, -, rfl⟩ := (chain_holds (l ^ 2) x).mp (h x)
    exact Nat.cast_comm k y
  have hZ : Formula.Holds (.forallX (chain (l ^ 2))) (0 : ZMod (l ^ 2)) := by
    intro x
    have : NeZero (l ^ 2) := ⟨pow_ne_zero 2 hprime.ne_zero⟩
    exact (chain_holds (l ^ 2) x).mpr ⟨x.val, ZMod.val_lt x, (ZMod.natCast_zmod_val x).symm⟩
  have h1 : p.val.Holds (0 : ZMod (l ^ 2)) := hmax _ hq (ZMod (l ^ 2)) hZ
  have h2 : p.val.Holds (0 : S l) := by
    refine (transfer (polys p.val) ?_ ?_ p.val (fun f hf => hf) 0 0 ?_).mp h1
    · intro x
      obtain ⟨c, rfl⟩ := ZMod.intCast_surjective x
      exact ⟨(c : S l), fun f _ => match1 l c f⟩
    · exact match2 l _ (by omega)
    · intro f _
      simpa using match1 l 0 f
  exact noncomm l (by omega) (hp (S l) h2)
