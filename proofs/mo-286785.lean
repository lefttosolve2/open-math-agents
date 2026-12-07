import OMAStatements.S_mo_286785
import Mathlib


namespace MO286785Extension

/-- One-point extension interface: arbitrary finite prime-power residue constraints can be
met at a fresh index while preserving an existing prefix and imposing an arbitrary lower bound. -/
theorem one_point_extension {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (e r : ℕ → ℕ) (n L : ℕ) (F : ℕ → ℕ) :
    ∃ G : ℕ → ℕ, (∀ x < n, G x = F x) ∧ L ≤ G n ∧
      ∀ p ∈ P, G n ≡ r p [MOD p ^ e p] := by
  let s (p : ℕ) := p ^ e p
  have hn : ∀ p ∈ P, s p ≠ 0 := fun p hp => pow_ne_zero _ (hP p hp).ne_zero
  have hc : Set.Pairwise (P : Set ℕ) (fun p q => Nat.Coprime (s p) (s q)) := by
    intro p hp q hq hpq
    exact (((Nat.coprime_primes (hP p hp) (hP q hq)).2 hpq).pow_left _).pow_right _
  let z := Nat.chineseRemainderOfFinset r s P hn hc
  let D := ∏ p ∈ P, s p
  have hD : 0 < D := Finset.prod_pos (fun p hp => Nat.pos_of_ne_zero (hn p hp))
  let v := (z : ℕ) + D * L
  have hv : L ≤ v := by
    have := Nat.le_mul_of_pos_left L hD
    omega
  have hvp : ∀ p ∈ P, v ≡ r p [MOD s p] := by
    intro p hp
    have hz := z.property p hp
    have hdvd : s p ∣ D := Finset.dvd_prod_of_mem s hp
    have hzero : D * L ≡ 0 [MOD s p] :=
      Nat.modEq_zero_iff_dvd.mpr (hdvd.trans (dvd_mul_right D L))
    exact (by simpa only [v, add_zero] using hz.add hzero)
  refine ⟨Function.update F n v, ?_, ?_, ?_⟩
  · intro x hx
    simp [Function.update, Nat.ne_of_lt hx]
  · simp [Function.update]
    exact hv
  · intro p hp
    simpa [s] using hvp p hp

end MO286785Extension


namespace MO286785Transfer

/-- The full old-prefix transfer for one prime. The input congruences are
ordered by index, whereas the remainder need not be smaller than x. -/
theorem old_residue {F : ℕ → ℕ} {n x t p k : ℕ} (ht : 1 < t) (hx : x < n)
    (hd : t^k ∣ n-x)
    (old : ∀ a b, a < b → b < n → a ≡ b [MOD t^k] → F a ≡ F b [MOD p^k]) :
    F (n % t^(Nat.log t n)) ≡ F x [MOD p^k] := by
  have hn : n ≠ 0 := by omega
  have hk : k ≤ Nat.log t n := Nat.le_log_of_pow_le ht
    ((Nat.le_of_dvd (Nat.sub_pos_of_lt hx) hd).trans (Nat.sub_le n x))
  let r := n % t^(Nat.log t n)
  have hr : r < n := (Nat.mod_lt _ (pow_pos (by omega : 0 < t) _)).trans_le
    (Nat.pow_log_le_self t hn)
  have hrx : r ≡ x [MOD t^k] :=
    ((Nat.mod_modEq n (t^(Nat.log t n))).of_dvd (pow_dvd_pow t hk)).trans
      (((Nat.modEq_iff_dvd' hx.le).2 hd).symm)
  change F r ≡ F x [MOD p^k]
  rcases lt_trichotomy r x with h | h | h
  · exact old _ _ h hx hrx
  · rw [h]
  · exact (old _ _ h hr hrx.symm).symm

end MO286785Transfer


/-! Assembly fragment: place after MO286785Extension.one_point_extension
and MO286785Transfer.old_residue. -/
namespace MO286785ExtensionInvariant

theorem extend (t F : ℕ → ℕ) (n L : ℕ) (cut : ∀ p, p+3 ≤ t p)
    (old : ∀ p : ℕ, p.Prime → ∀ k a b : ℕ, a < b → b < n →
      a ≡ b [MOD t p ^ k] → F a ≡ F b [MOD p ^ k]) :
    ∃ G : ℕ → ℕ, (∀ x < n, G x = F x) ∧ L ≤ G n ∧
      ∀ p : ℕ, p.Prime → ∀ k a b : ℕ, a < b → b < n+1 →
        a ≡ b [MOD t p ^ k] → G a ≡ G b [MOD p ^ k] := by
  classical
  let P := (Finset.range n).filter Nat.Prime
  let e := fun p => Nat.log (t p) n
  obtain ⟨G,hG,hL,hcrt⟩ := MO286785Extension.one_point_extension (P := P)
    (fun _ hp => (Finset.mem_filter.mp hp).2) e (fun p => F (n % t p ^ e p)) n L F
  refine ⟨G,hG,hL,?_⟩
  intro p hp k a b hab hb hmod
  by_cases hbn : b < n
  · rw [hG a (hab.trans hbn), hG b hbn]; exact old p hp k a b hab hbn hmod
  have hbe : b = n := by omega
  subst b
  rw [hG a hab]
  cases k with
  | zero => simp [Nat.ModEq, Nat.mod_one]
  | succ k =>
    have hd := (Nat.modEq_iff_dvd' hab.le).1 hmod
    have hpow : t p ^ (k+1) ≤ n :=
      (Nat.le_of_dvd (Nat.sub_pos_of_lt hab) hd).trans (Nat.sub_le n a)
    have ht : 1 < t p := by have := cut p; omega
    have hpk : p ∈ P := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr ?_, hp⟩
      have hlow : t p ≤ t p ^ (k+1) := by
        simpa using (pow_le_pow_right₀ ht.le (show 1 ≤ k+1 by omega))
      have := cut p
      omega
    have hke : k+1 ≤ e p := Nat.le_log_of_pow_le ht hpow
    have hr := MO286785Transfer.old_residue (F := F) (p := p) ht hab hd (old p hp (k+1))
    exact (((hcrt p hpk).of_dvd (pow_dvd_pow p hke)).trans hr).symm

end MO286785ExtensionInvariant


namespace MO286785Prefix

/-- Prefix-local constraints extend to one infinite function whenever each valid
finite prefix can be extended without changing its entries. The local predicate
`P n f` concerns indices strictly below `n`. -/
theorem build (P : ℕ → (ℕ → ℕ) → Prop)
    (base : ∃ f, P 0 f)
    (locality : ∀ n f g, (∀ i < n, f i = g i) → P n f → P n g)
    (step : ∀ n f, P n f → ∃ g, (∀ i < n, g i = f i) ∧ P (n+1) g) :
    ∃ F, ∀ n, P n F := by
  classical
  let extend (n : ℕ) (a : {f // P n f}) : {f // P (n+1) f} :=
    ⟨(step n a.1 a.2).choose, (step n a.1 a.2).choose_spec.2⟩
  let a (n : ℕ) : {f // P n f} := Nat.rec (motive := fun k => {f // P k f})
    ⟨base.choose, base.choose_spec⟩ extend n
  have succ_eq (n i : ℕ) (hi : i < n) : (a (n+1)).1 i = (a n).1 i :=
    (step n (a n).1 (a n).2).choose_spec.1 i hi
  have agree (i k : ℕ) (hik : i < k) : (a k).1 i = (a (i+1)).1 i := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h : k = i
      · subst k; rfl
      · have hk : i < k := by omega
        exact (succ_eq k i hk).trans (ih hk)
  refine ⟨fun i => (a (i+1)).1 i, ?_⟩
  intro n
  exact locality n (a n).1 _ (fun i hi => agree i n hi) (a n).2

end MO286785Prefix

namespace MO286785Global

def seed : ℕ → ℕ := fun i => if i = 1 then 2 else if i = 2 then 1 else 0

def Bounds (n : ℕ) (f : ℕ → ℕ) := ∀ i < n, (i < 3 → f i = seed i) ∧ (3 ≤ i → i ≤ f i)

def Cong (t : ℕ → ℕ) (n : ℕ) (f : ℕ → ℕ) := ∀ p : ℕ, p.Prime → ∀ k a b : ℕ, a < b → b < n → a ≡ b [MOD t p ^ k] → f a ≡ f b [MOD p ^ k]

theorem global (t : ℕ → ℕ) (cut : ∀ p, p+3 ≤ t p) :
    ∃ F : ℕ → ℕ, F 0 = 0 ∧ F 1 = 2 ∧ F 2 = 1 ∧ (∀ i, 3 ≤ i → i ≤ F i) ∧
      ∀ p : ℕ, p.Prime → ∀ k a b : ℕ, a < b → a ≡ b [MOD t p ^ k] → F a ≡ F b [MOD p ^ k] := by
  obtain ⟨F, hF⟩ := MO286785Prefix.build (fun n f => Bounds n f ∧ Cong t n f)
    (base := ⟨seed, (fun _ hi => by omega), (fun _ _ _ _ _ _ hb => by omega)⟩)
    (locality := by
      intro n f g hag h
      constructor
      · intro i hi; rw [← hag i hi]; exact h.1 i hi
      · intro p hp k a b hab hb hc
        rw [← hag a (hab.trans hb), ← hag b hb]; exact h.2 p hp k a b hab hb hc)
    (step := by
      intro n f h
      by_cases hn : n < 3
      · refine ⟨seed, fun i hi => ((h.1 i hi).1 (hi.trans hn)).symm, ?_, ?_⟩
        · intro i hi; exact ⟨fun _ => rfl, fun h3 => by omega⟩
        · intro p hp k a b hab hb hc
          by_cases hk : k = 0
          · simp [hk, Nat.ModEq, Nat.mod_one]
          · have hd := (Nat.modEq_iff_dvd' hab.le).1 hc
            have hd' := (dvd_pow_self (t p) hk).trans hd
            have := Nat.le_of_dvd (Nat.sub_pos_of_lt hab) hd'
            have := cut p
            omega
      · obtain ⟨g,hg,hl,hc⟩ := MO286785ExtensionInvariant.extend t f n n cut h.2
        refine ⟨g,hg,?_,hc⟩
        intro i hi
        by_cases hin : i < n
        · rw [hg i hin]; exact h.1 i hin
        · have he : i = n := by omega
          subst i; exact ⟨fun ht => False.elim (hn ht),fun _ => hl⟩)
  refine ⟨F, ((hF 3).1 0 (by decide)).1 (by decide), ((hF 3).1 1 (by decide)).1 (by decide), ((hF 3).1 2 (by decide)).1 (by decide), ?_, ?_⟩
  · intro i hi; exact ((hF (i+1)).1 i (by omega)).2 hi
  · intro p hp k a b hab hc; exact (hF (b+1)).2 p hp k a b hab (by omega) hc

end MO286785Global

namespace MO286785PrimeSource

noncomputable def t (p : ℕ) : ℕ := Nat.nth Nat.Prime (p + 3)

theorem prime (p : ℕ) : (t p).Prime := Nat.prime_nth_prime _

theorem lower (p : ℕ) : p + 3 ≤ t p :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).le_apply

theorem mono : StrictMono t := fun _ _ h =>
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Nat.add_lt_add_right h 3)

/-- All nonvacuous prime-power congruences for the next interpolation stage
have output prime less than the stage. The initial three values 0,1,2 impose
no constraints on one another. -/
theorem cutoff {p k x y : ℕ} (hk : 0 < k) (hlt : x < y) (h : t p ^ k ∣ y-x) :
    p + 3 ≤ y ∧ 2 < y := by
  have hd : t p ∣ y-x := (dvd_pow_self (t p) (by omega : k ≠ 0)).trans h
  have hp := Nat.le_of_dvd (by omega : 0 < y-x) hd
  have := lower p
  omega

theorem interface : Function.Injective t ∧ (∀ p, (t p).Prime) ∧
    (∀ p, p + 3 ≤ t p) ∧ ∀ p k x y : ℕ, 0 < k → x < y → t p ^ k ∣ y - x → p + 3 ≤ y ∧ 2 < y :=
  ⟨mono.injective, prime, lower, fun _ _ _ _ hk hxy h => cutoff hk hxy h⟩

end MO286785PrimeSource

namespace MO286785Source

/-- Multiply all required input prime powers, then enlarge by a factor congruent to one modulo x. -/
theorem modulus_of_prime_powers {x L : ℕ} (hx : 0 < x) (P : Finset ℕ) (t e : ℕ → ℕ)
    (ht : ∀ p ∈ P, 0 < t p) (hc : ∀ p ∈ P, x.Coprime (t p)) :
    ∃ M : ℕ, L < M ∧ x.Coprime M ∧ ∀ p ∈ P, t p ^ e p ∣ M := by
  let Q := ∏ p ∈ P, t p ^ e p
  have hQ : 0 < Q := Finset.prod_pos (fun p hp => pow_pos (ht p hp) _)
  have hcQ : x.Coprime Q := Nat.Coprime.prod_right (fun p hp => Nat.Coprime.pow_right _ (hc p hp))
  have haux : x.Coprime (x*L+1) := (Nat.coprime_mul_left_add_right x 1 L).2 (Nat.coprime_one_right x)
  refine ⟨Q * (x*L+1), ?_, hcQ.mul_right haux, ?_⟩
  · calc L < x*L+1 := Nat.lt_succ_of_le (Nat.le_mul_of_pos_left L hx)
         _ ≤ Q * (x*L+1) := Nat.le_mul_of_pos_left _ hQ
  · intro p hp
    exact (Finset.dvd_prod_of_mem (fun r => t r ^ e r) hp).trans (dvd_mul_right Q _)

end MO286785Source

namespace MO286785Recombine

/-- CRT uniqueness for natural remainders, including the empty modulus factorization. -/
theorem gather {b u v : ℕ} (hb : 0 < b)
    (h : ∀ p ∈ b.primeFactors, u ≡ v [MOD p ^ b.factorization p]) : u ≡ v [MOD b] := by
  have ordered {a c : ℕ} (hac : a ≤ c)
      (hc : ∀ p ∈ b.primeFactors, a ≡ c [MOD p ^ b.factorization p]) : a ≡ c [MOD b] := by
    apply (Nat.modEq_iff_dvd' hac).mpr
    refine (Nat.dvd_iff_prime_pow_dvd_dvd (c-a) b).mpr fun p k hp hpk => ?_
    cases k with
    | zero => simp
    | succ k =>
      have hpb := (dvd_pow_self p (Nat.succ_ne_zero k)).trans hpk
      have hmem := Nat.mem_primeFactors.mpr ⟨hp,hpb,hb.ne'⟩
      have hle := (hp.pow_dvd_iff_le_factorization hb.ne').mp hpk
      exact (pow_dvd_pow p hle).trans ((Nat.modEq_iff_dvd' hac).mp (hc p hmem))
  rcases le_total u v with huv|hvu
  · exact ordered huv h
  · exact (ordered hvu (fun p hp => (h p hp).symm)).symm

/-- Local prime-power moduli on the source give the desired modulus on the target. -/
theorem control {F t : ℕ → ℕ} {b x M : ℕ} (hb : 0 < b)
    (hx : 0 < x) (hF : (F x).Coprime b)
    (transfer : ∀ p, p.Prime → t p ∣ x → p ∣ F x)
    (cong : ∀ p k y, p.Prime → x < y → ¬ t p ∣ x → t p ^ k ∣ y - x → F y ≡ F x [MOD p ^ k])
    (hM : ∀ p ∈ b.primeFactors, t p ^ b.factorization p ∣ M) :
    ∀ y, x < y → M ∣ y-x → F y ≡ F x [MOD b] := by
  intro y hxy hdiv
  apply gather hb
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hnot : ¬ t p ∣ x := by
    intro ht
    have hd := Nat.dvd_gcd (transfer p hpp ht) (Nat.dvd_of_mem_primeFactors hp)
    rw [hF.gcd_eq_one] at hd
    exact hpp.not_dvd_one hd
  exact cong p _ y hpp hxy hnot ((hM p hp).trans hdiv)

end MO286785Recombine

namespace MO286785Cont

abbrev top : TopologicalSpace ℕ+ := TopologicalSpace.generateFrom
    {S | ∃ a b : ℕ+, Nat.Coprime a b ∧ S = {x : ℕ+ | ∃ n : ℕ, (x : ℕ) = a + b * n}}

/-- A sufficiently large coprime input modulus controlling each output modulus suffices. -/
theorem continuous_of_moduli (F : ℕ → ℕ) (hf : ∀ x, 0<x → 0<F x)
    (grow : ∀ y, 3 ≤ y → y ≤ F y)
    (localModuli : ∀ x b L : ℕ, 0<x → 0<b → (F x).Coprime b →
      ∃ M : ℕ, L ≤ M ∧ x.Coprime M ∧ ∀ y, x < y → M ∣ y-x → F y ≡ F x [MOD b]) :
    @Continuous ℕ+ ℕ+ top top (fun x => ⟨F x, hf x x.2⟩) := by
  letI : TopologicalSpace ℕ+ := top
  apply continuous_generateFrom_iff.mpr
  rintro S ⟨a,b,hab,rfl⟩
  rw [isOpen_iff_mem_nhds]
  intro x hx
  change ∃ n : ℕ, F x = (a:ℕ) + (b:ℕ)*n at hx
  obtain ⟨n, hn⟩ := hx
  have hcop : (F x).Coprime b := by
    rw [hn, Nat.mul_comm (b:ℕ) n]
    exact (Nat.coprime_add_mul_right_left ..).2 hab
  obtain ⟨M,hl,hm,hy⟩ := localModuli x b (F x + 3) x.2 b.2 hcop
  let m : ℕ+ := ⟨M, by omega⟩
  let U := {y : ℕ+ | ∃ k : ℕ, (y:ℕ) = (x:ℕ) + M*k}
  have ho : IsOpen U := TopologicalSpace.isOpen_generateFrom_of_mem ⟨x, m, hm, rfl⟩
  have xm : x ∈ U := ⟨0, by simp⟩
  apply Filter.mem_of_superset (ho.mem_nhds xm)
  rintro y ⟨k,hk⟩
  change ∃ j : ℕ, F y = (a:ℕ) + (b:ℕ)*j
  cases k with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero] at hk
    have he : y=x := Subtype.ext hk
    exact he ▸ ⟨n,hn⟩
  | succ k =>
    have hpos := x.2
    have hdk : M ≤ M*(k+1) := by rw [Nat.mul_succ]; omega
    have hxy : (x:ℕ)<y := by omega
    have hmod := hy y hxy (show M ∣ (y:ℕ)-x from ⟨k+1, by omega⟩)
    have hFy := grow y (by omega)
    have hF : (a:ℕ) ≡ F x [MOD (b:ℕ)] := (Nat.modEq_iff_exists_eq_add (by omega)).2 ⟨n,hn⟩
    exact (Nat.modEq_iff_exists_eq_add (by omega)).mp (hF.trans hmod.symm)

end MO286785Cont
namespace MO286785Finish

open MO286785PrimeSource

theorem exists_map : ∃ f : ℕ+ → ℕ+, @Continuous ℕ+ ℕ+ MO286785Cont.top MO286785Cont.top f ∧ (∃ x y : ℕ+, f x ≠ f y) ∧ ∃ x : ℕ+, x ≠ 1 ∧ f x = 1 := by
  obtain ⟨F,h0,h1,h2,grow,cong⟩ := MO286785Global.global t lower
  have pos (x : ℕ) (hx : 0 < x) : 0 < F x := by
    by_cases h : 3 ≤ x
    · exact lt_of_lt_of_le hx (grow _ h)
    · rcases (show x=1 ∨ x=2 by omega) with h | h <;> subst x <;> omega
  let f : ℕ+ → ℕ+ := fun x => ⟨F x, pos x x.2⟩
  refine ⟨f, MO286785Cont.continuous_of_moduli F pos grow ?_, ⟨1,2,?_⟩, ⟨2, by decide, ?_⟩⟩
  · intro x b L hx hb hFx
    have transDiv (p : ℕ) (hp : p.Prime) (hd : t p ∣ x) : p ∣ F x := by
      have hm : 0 ≡ x [MOD t p ^ 1] := ((Nat.modEq_zero_iff_dvd.2 (by simpa using hd))).symm
      have hh := (cong p hp 1 0 x hx hm).symm
      rw [h0,pow_one] at hh
      exact Nat.modEq_zero_iff_dvd.1 hh
    have hcop (p : ℕ) (hp : p ∈ b.primeFactors) : x.Coprime (t p) := by
      apply Nat.Coprime.symm
      apply (prime p).coprime_iff_not_dvd.mpr
      intro hd
      have hg := Nat.dvd_gcd (transDiv p (Nat.prime_of_mem_primeFactors hp) hd) (Nat.dvd_of_mem_primeFactors hp)
      exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one (by simpa only [hFx.gcd_eq_one] using hg)
    obtain ⟨M,hM,hm,hdiv⟩ := MO286785Source.modulus_of_prime_powers (L := L) hx b.primeFactors t (fun p => b.factorization p) (fun p _ => (prime p).pos) hcop
    refine ⟨M,hM.le,hm,MO286785Recombine.control hb hx hFx transDiv ?_ hdiv⟩
    intro p k y hp hxy _ hd
    exact (cong p hp k x y hxy ((Nat.modEq_iff_dvd' hxy.le).2 hd)).symm
  · intro he
    have hh : F 1 = F 2 := congrArg Subtype.val he
    omega
  · exact Subtype.ext h2

end MO286785Finish

theorem OMA.solution : type_of% @OMA.S_mo_286785.main := by
  exact MO286785Finish.exists_map
