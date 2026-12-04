import OMAReductions.R_oeis_a373421_R1_H2_R1

/-!
# Practical numbers plus pentagonal numbers
Credit: @ordinarybob. The divisor and 2-3-smooth congruence lemmas come from the
merged project reduction by JackMHLuna (commit b86a9d024f) and the practical
number lemmas credited there to @timzbinden08-afk. The new results here are
the uniform short-root window and the explicit prime-square bound.
For any prime p ≥ 5 with p² dividing 24n+1, all n ≥ 24p⁴ are represented.
In particular the assigned range is settled for n = 1 mod 25 and n = 2 mod 49.
The two residual steps distinguish squarefree discriminants from large square
factors. Both exclude a finite, purely arithmetic sufficient condition:
only bounded primes, powers, and indices can satisfy the displayed inequalities.
-/

/- The complete-divisor and product lemmas are adapted from @timzbinden08-afk,
proofs/oeis-a373421.R1.H2.R1.H1.lean, under the upstream Apache-2.0 license.
Margenstern's product lemma is also Lemma 4 in Somu and Tran (2024). -/
namespace OMA.PracticalTailFoundation
open OMA.S_oeis_a373421

/-- Every number up to the total of a complete finset is a sum of some of its elements. -/
lemma complete_subsetSum (S : Finset ℕ) (hS : (∀ x ∈ S, x ≤ 1 + ∑ y ∈ S.filter (· < x), y)) :
    ∀ N ≤ ∑ y ∈ S, y, ∃ T ⊆ S, ∑ y ∈ T, y = N := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro N hN
    exact ⟨∅, Finset.empty_subset _, by simp at hN ⊢; omega⟩
  | insert M S hlt ih =>
    have hMS : M ∉ S := fun h => lt_irrefl _ (hlt M h)
    have hS' : (∀ x ∈ S, x ≤ 1 + ∑ y ∈ S.filter (· < x), y) := by
      intro x hx
      have h1 := hS x (Finset.mem_insert_of_mem hx)
      have hxM := hlt x hx
      rwa [Finset.filter_insert, if_neg (by omega)] at h1
    have hM := hS M (Finset.mem_insert_self M S)
    rw [Finset.filter_insert, if_neg (lt_irrefl M), Finset.filter_true_of_mem hlt] at hM
    intro N hN
    rw [Finset.sum_insert hMS] at hN
    by_cases h : N ≤ ∑ y ∈ S, y
    · obtain ⟨T, hT, hsum⟩ := ih hS' N h
      exact ⟨T, hT.trans (Finset.subset_insert M S), hsum⟩
    · obtain ⟨T, hT, hsum⟩ := ih hS' (N - M) (by omega)
      refine ⟨insert M T, Finset.insert_subset_insert M hT, ?_⟩
      have hMT : M ∉ T := fun h => hMS (hT h)
      rw [Finset.sum_insert hMT, hsum]
      omega

/-- The divisors of a practical number form a complete finset. -/
lemma complete_divisors {m : ℕ} (hm : IsPractical m) : (∀ x ∈ m.divisors, x ≤ 1 + ∑ y ∈ m.divisors.filter (· < x), y) := by
  intro x hx
  have hxm : x ≤ m := Nat.divisor_le hx
  have hx0 : 0 < x := Nat.pos_of_mem_divisors hx
  obtain ⟨T, hT, hsum⟩ := hm.2 (x - 1) (by omega)
  have hsub : T ⊆ m.divisors.filter (· < x) := by
    intro d hd
    rw [Finset.mem_filter]
    refine ⟨hT hd, ?_⟩
    have hdle : d ≤ ∑ i ∈ T, i := Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hd
    omega
  have h2 : ∑ i ∈ T, i ≤ ∑ y ∈ m.divisors.filter (· < x), y :=
    Finset.sum_le_sum_of_subset (f := fun i : ℕ => i) hsub
  omega

/-- A practical number represents every number up to the sum of its divisors. -/
lemma practical_subsetSum_sigma {m : ℕ} (hm : IsPractical m) {N : ℕ}
    (hN : N ≤ ∑ d ∈ m.divisors, d) : ∃ T ⊆ m.divisors, ∑ d ∈ T, d = N :=
  complete_subsetSum _ (complete_divisors hm) N hN

/-- Margenstern's lemma: if `m` is practical and `0 < n ≤ σ(m) + 1` then `m * n` is practical. -/
lemma practical_mul {m n : ℕ} (hm : IsPractical m) (hn0 : 0 < n)
    (hn : n ≤ ∑ d ∈ m.divisors, d + 1) : IsPractical (m * n) := by
  have hmn : 0 < m * n := Nat.mul_pos hm.1 hn0
  refine ⟨hmn, ?_⟩
  intro N hN
  have hr : N % n < n := Nat.mod_lt _ hn0
  have hq : N / n ≤ m := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact hN)
  obtain ⟨R, hR, hRs⟩ := practical_subsetSum_sigma hm (N := N % n) (by omega)
  obtain ⟨Q, hQ, hQs⟩ := hm.2 (N / n) hq
  refine ⟨R ∪ Q.image (n * ·), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Nat.mem_divisors.mpr
        ⟨Dvd.dvd.mul_right (Nat.dvd_of_mem_divisors (hR hx)) n, hmn.ne'⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      refine Nat.mem_divisors.mpr ⟨?_, hmn.ne'⟩
      rw [Nat.mul_comm m n]
      exact Nat.mul_dvd_mul_left n (Nat.dvd_of_mem_divisors (hQ hd))
  · have hdisj : Disjoint R (Q.image (n * ·)) := by
      rw [Finset.disjoint_left]
      intro x hxR hxQ
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hxQ
      have hd0 : 0 < d := Nat.pos_of_mem_divisors (hQ hd)
      have h1 : n * d ≤ N % n := by
        rw [← hRs]; exact Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hxR
      have h2 : n ≤ n * d := Nat.le_mul_of_pos_right n hd0
      omega
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hn0 h),
      ← Finset.mul_sum, hRs, hQs]
    have := Nat.div_add_mod N n
    omega

lemma practical_one : IsPractical 1 := by
  refine ⟨Nat.one_pos, ?_⟩
  intro m hm
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
  · exact ⟨∅, Finset.empty_subset _, by simp⟩
  · exact ⟨{1}, by simp, by simp⟩

lemma one_le_sigma {m : ℕ} (hm : 0 < m) : 1 ≤ ∑ d ∈ m.divisors, d :=
  Finset.single_le_sum (f := fun d => d) (fun i _ => Nat.zero_le i)
    (Nat.one_mem_divisors.mpr hm.ne')

lemma practical_two_pow (a : ℕ) : IsPractical (2 ^ a) := by
  induction a with
  | zero => simpa using practical_one
  | succ a ih =>
    rw [pow_succ]
    exact practical_mul ih (by norm_num) (by have := one_le_sigma ih.1; omega)

/-- Scaling every divisor of m by k gives distinct divisors of k*m. -/
theorem sigma_mul_lower (k m : ℕ) (hk : 0 < k) (hm : 0 < m) :
    k * (∑ d ∈ m.divisors, d) ≤ ∑ d ∈ (k*m).divisors, d := by
  let S := m.divisors.image (k * ·)
  have sub : S ⊆ (k*m).divisors := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left k (Nat.dvd_of_mem_divisors hd),
      (Nat.mul_pos hk hm).ne'⟩
  have H := Finset.sum_le_sum_of_subset (f:=fun x : ℕ => x) sub
  dsimp [S] at H
  rwa [Finset.sum_image (fun x _ y _ eq => Nat.eq_of_mul_eq_mul_left hk eq),
    ← Finset.mul_sum] at H

theorem practical_smooth (a b : ℕ) (ha : 1≤a) : IsPractical (2^a*3^b) := by
  induction b with
  | zero => simpa using practical_two_pow a
  | succ b ih =>
    rw [pow_succ, ← Nat.mul_assoc]
    apply practical_mul ih (by decide)
    have H : 2 ≤ 2^a*3^b := by
      exact le_trans (by simpa using (Nat.pow_le_pow_right (by decide : 0<2) ha))
        (Nat.le_mul_of_pos_right _ (by positivity))
    have H' := Finset.single_le_sum (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self _ ih.1.ne')
    omega

end OMA.PracticalTailFoundation


namespace OMA.PracticalTailFoundation
open OMA.S_oeis_a373421

theorem even_index (x : ℕ) : polygonal (2*x) = x*(6*x-1) := by
  unfold polygonal
  rw [show 3*(2*x)=6*x by ring, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0<2)]

theorem cast_even_index (q x : ℕ) : (polygonal (2*x) : ZMod q) = x*(6*x-1) := by
  rw [even_index]
  cases x with
  | zero => simp
  | succ x =>
    have h : 1≤6*(x+1) := by omega
    push_cast [Nat.cast_sub h]
    ring

/-- Even-indexed pentagonal numbers permute the residues modulo any 2-3-smooth modulus. -/
theorem even_index_surjective (a b n : ℕ) :
    ∃ u < 2^a*3^b, polygonal (2*u) ≡ n [MOD 2^a*3^b] := by
  let t := 2^a * 3^b
  have ht : 0<t := by dsimp [t]; positivity
  have : NeZero t := ⟨ht.ne'⟩
  let f (x : ZMod t) := x*(6*x-1)
  have inj : Function.Injective f := by
    intro x y eq
    let z : ℤ := 6*((x+y).val:ℤ)-1
    have h2 : IsCoprime z 2 := ⟨-1, 3*((x+y).val:ℤ), by dsimp [z]; ring⟩
    have h3 : IsCoprime z 3 := ⟨-1, 2*((x+y).val:ℤ), by dsimp [z]; ring⟩
    have cp : IsCoprime z (t:ℤ) := by
      dsimp [t]; exact h2.pow_right.mul_right h3.pow_right
    have U := (ZMod.coe_int_isUnit_iff_isCoprime z t).mpr cp.symm
    have cz : (z : ZMod t) = 6*(x+y)-1 := by
      dsimp [z]; push_cast; rw [ZMod.natCast_zmod_val]
    rw [cz] at U
    apply U.mul_left_cancel
    dsimp [f] at eq
    linear_combination eq
  obtain ⟨x,xe⟩ := Finite.surjective_of_injective inj (n : ZMod t)
  refine ⟨x.val, ZMod.val_lt x, ?_⟩
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [cast_even_index]
  change (x.val : ZMod t)*(6*(x.val : ZMod t)-1) = _
  rwa [ZMod.natCast_zmod_val]


end OMA.PracticalTailFoundation

open OMA.S_oeis_a373421
open OMA.PracticalTailFoundation
namespace OMA.PentagonalDensity

theorem sigma_bound {z : ℕ} (hz : 0<z) (h : 144 ∣ z) :
    403*z ≤ 144*(∑ d ∈ z.divisors,d) := by
  obtain ⟨k,hk⟩ := h
  have hk' : 0<k := by omega
  have hh := sigma_mul_lower k 144 hk' (by decide)
  have val : (∑ d ∈ (144:ℕ).divisors,d) = 403 := by decide
  rw [val, Nat.mul_comm k 144,←hk] at hh
  nlinarith only [Nat.mul_le_mul_left 144 hh,hk]

/-- A uniform interval works for all primes and all admissible smooth moduli. -/
theorem root_window {p t v n : ℕ} (hp : 0<p) (ht : IsPractical t) (hpt : p ≤ t)
    (div : 144 ∣ p*t) (root : polygonal (2*v) ≡ n [MOD p*t])
    (space : 3*v < 2*(p*t)) (lo : 8*(p*t)^2 ≤ 3*n) (hi : 144*n ≤ 403*(p*t)^2) :
    IsRepresentable n := by
  let z := p*t
  have zp : 0<z := Nat.mul_pos hp ht.1
  change 3*v < 2*z at space
  change 8*z^2 ≤ 3*n at lo
  change 144*n ≤ 403*z^2 at hi
  have vi : polygonal (2*v) < n := by
    rw [even_index]
    have b := Nat.mul_le_mul_left v (Nat.sub_le (6*v) 1)
    have sq := Nat.pow_lt_pow_left space (by decide : 2 ≠ 0)
    nlinarith only [b,sq,lo]
  obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' vi.le).mp root
  have eq : z*q + polygonal (2*v) = n := by dsimp [z]; omega
  have qp : 0 < q := by
    cases q with
    | zero => exact False.elim (vi.ne (by simpa using eq))
    | succ q => omega
  have tσ : t ≤ ∑ d ∈ t.divisors,d := Finset.single_le_sum (fun i _ => Nat.zero_le i)
    (Nat.mem_divisors_self _ ht.1.ne')
  have zpra : IsPractical z := by
    dsimp [z]; rw [mul_comm]; exact practical_mul ht hp (by omega)
  have sig := sigma_bound zp div
  have qle : q ≤ ∑ d ∈ z.divisors,d := by
    apply Nat.le_of_mul_le_mul_left _ zp
    have h1 : z*q ≤ n := by omega
    have h2 := Nat.mul_le_mul_left z sig
    nlinarith only [h2,hi,Nat.mul_le_mul_left 144 h1]
  exact ⟨z*q,2*v,practical_mul zpra qp (by omega),eq⟩

theorem lift_window (p a b n g : ℕ) (cp : Nat.Coprime p (2^a*3^b))
    (tab : ∀ u : ℕ, ∃ j < g, polygonal (2*(u+j*(2^a*3^b))) ≡ n [MOD p]) :
    ∃ v < g*(2^a*3^b), polygonal (2*v) ≡ n [MOD p*(2^a*3^b)] := by
  let t := 2^a*3^b
  have tp : 0<t := by dsimp [t]; positivity
  have : NeZero t := ⟨tp.ne'⟩
  obtain ⟨u,hu,modt⟩ := even_index_surjective a b n
  obtain ⟨j,hj,modp⟩ := tab u
  have ub : u+j*t < g*t := by
    have up := Nat.mul_le_mul_right t (show j+1 ≤ g by omega)
    change u<t at hu
    rw [Nat.add_mul,one_mul] at up
    omega
  refine ⟨u+j*t,ub,(Nat.modEq_and_modEq_iff_modEq_mul cp).mp ⟨modp,?_⟩⟩
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  have old := (ZMod.natCast_eq_natCast_iff ..).mpr modt
  change (polygonal (2*u) : ZMod t) = n at old
  change (polygonal (2*(u+j*t)) : ZMod t) = n
  simpa only [cast_even_index,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,add_zero] using old

end OMA.PentagonalDensity

open OMA.S_oeis_a373421
open OMA.PracticalTailFoundation
namespace OMA.PentagonalDensity

theorem ramified_lift (p a n : ℕ) [Fact (Nat.Prime p)] (hp : 5≤p)
    (ram : p^2 ∣ 24*n+1) :
    ∃ v < p*2^a, polygonal (2*v) ≡ n [MOD p^2*2^a] := by
  let t : ℕ := 2^a
  have prime : Nat.Prime p := Fact.out
  have cop (k : ℕ) (hk : 0<k) (h : k<p) : Nat.Coprime p k :=
    prime.coprime_iff_not_dvd.mpr (fun dv => h.not_ge (Nat.le_of_dvd hk dv))
  have ct := (cop 2 (by decide) (by omega)).pow_right a
  have c3 := cop 3 (by decide) (by omega)
  have c24 : Nat.Coprime p 24 := (show Nat.Coprime p (2^3*3) from
    ((cop 2 (by decide) (by omega)).pow_right 3).mul_right c3)
  have c12 : Nat.Coprime p 12 := (show Nat.Coprime p (2^2*3) from
    ((cop 2 (by decide) (by omega)).pow_right 2).mul_right c3)
  have tn : (t:ZMod p) ≠ 0 := fun h => by
    have d := (ZMod.natCast_eq_zero_iff t p).mp h
    have := ct.gcd_eq_one
    rw [Nat.gcd_eq_left d] at this; omega
  have u12 : IsUnit (12:ZMod p) :=
    (ZMod.isUnit_iff_coprime 12 p).mpr c12.symm
  have u24 : IsUnit (24:ZMod (p^2)) :=
    (ZMod.isUnit_iff_coprime 24 (p^2)).mpr (c24.pow_left 2).symm
  have tab (u : ℕ) : ∃ j < p, polygonal (2*(u+j*t)) ≡ n [MOD p^2] := by
    let J : ZMod p := ((12:ZMod p)⁻¹-u)/(t:ZMod p)
    let v := u+J.val*t
    have val : (v:ZMod p) = (12:ZMod p)⁻¹ := by
      dsimp [v]
      push_cast
      rw [ZMod.natCast_zmod_val]
      dsimp [J]; rw [div_mul_cancel₀ _ tn]; ring
    have dv : (p:ℤ) ∣ 12*(v:ℤ)-1 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast; rw [val,mul_inv_cancel₀ u12.ne_zero,sub_self]
    have dv2 := pow_dvd_pow_of_dvd dv 2
    have null : ((12*(v:ZMod (p^2))-1)^2) = 0 := by
      have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd ((12*(v:ℤ)-1)^2) (p^2)).mpr
        (by exact_mod_cast dv2)
      push_cast at hh; exact hh
    have nr := (ZMod.natCast_eq_zero_iff (24*n+1) (p^2)).mpr ram
    push_cast at nr
    refine ⟨J.val,ZMod.val_lt J,(ZMod.natCast_eq_natCast_iff ..).mp ?_⟩
    change (polygonal (2*v):ZMod (p^2)) = n
    apply u24.mul_left_cancel
    rw [cast_even_index]
    linear_combination null - nr
  have hl := lift_window (p^2) a 0 n p (by simpa using ct.pow_left 2) (by simpa [t] using tab)
  simpa using hl

theorem ramified_window (p a n : ℕ) [Fact (Nat.Prime p)] (hp : 5≤p)
    (ram : p^2 ∣ 24*n+1) (tlarge : p≤2^a)
    (lo : 6*(p*2^a)^2 ≤ n) (hi : n≤(p^2*2^a)^2) : IsRepresentable n := by
  obtain ⟨v,hv,hr⟩ := ramified_lift p a n hp ram
  let t : ℕ := 2^a
  let z := p^2*t
  have tp : 0<t := by dsimp [t]; positivity
  have zp : 0<z := by dsimp [z]; positivity
  have vi : polygonal (2*v) < n := by
    rw [even_index]
    have b := Nat.mul_le_mul_left v (Nat.sub_le (6*v) 1)
    have sq := Nat.pow_lt_pow_left hv (by decide : 2≠0)
    nlinarith only [b,sq,lo]
  obtain ⟨q,he⟩ := (Nat.modEq_iff_dvd' vi.le).mp hr
  have eq : z*q+polygonal (2*v)=n := by dsimp [z,t]; omega
  have qpos : 0<q := by
    cases q with
    | zero => exact False.elim (vi.ne (by simpa using eq))
    | succ q => omega
  have step {w : ℕ} (hw : IsPractical w) (hle : p≤w) : IsPractical (p*w) := by
    have sig : w ≤ ∑ d ∈ w.divisors,d :=
      Finset.single_le_sum (fun i _ => Nat.zero_le i) (Nat.mem_divisors_self _ hw.1.ne')
    rw [mul_comm]; exact practical_mul hw (by omega) (by omega)
  have ptp := step (practical_two_pow a) tlarge
  have zz : IsPractical z := by
    dsimp [z]; rw [pow_two,mul_assoc]; exact step ptp (Nat.le_mul_of_pos_right _ tp)
  have sZ : z ≤ ∑ d ∈ z.divisors,d :=
    Finset.single_le_sum (fun i _ => Nat.zero_le i) (Nat.mem_divisors_self _ zp.ne')
  change n≤z^2 at hi
  have qle : q≤z := by
    apply Nat.le_of_mul_le_mul_left _ zp
    rw [←pow_two]; omega
  exact ⟨z*q,2*v,practical_mul zz qpos (by omega),eq⟩

theorem ramified_tail (p n : ℕ) [Fact (Nat.Prime p)] (hp : 5≤p)
    (large : 24*p^4 ≤ n) (ram : p^2 ∣ 24*n+1) : IsRepresentable n := by
  let A := 6*p^2
  have ap : 0<A := by dsimp [A]; positivity
  have an : A ≤ n := by
    dsimp [A]; have h : 1≤p^2 := Nat.succ_le_of_lt (pow_pos (by omega : 0<p) 2)
    nlinarith only [large, Nat.mul_le_mul_left (p^2) h]
  let a := Nat.log 4 (n/A)
  have qpos : 0<n/A := Nat.div_pos an ap
  have l := (Nat.le_div_iff_mul_le ap).mp (Nat.pow_log_le_self 4 qpos.ne')
  have u := (Nat.div_lt_iff_lt_mul ap).mp (Nat.lt_pow_succ_log_self (by decide : 1<4) (n/A))
  change 4^a*A ≤ n at l
  change n < 4^(a+1)*A at u
  have pow4 : 4^a = (2^a)^2 := by rw [←pow_mul,Nat.mul_comm a 2,pow_mul]; rfl
  rw [pow_succ,pow4] at u; rw [pow4] at l
  dsimp [A] at l u
  have ts : p≤2^a := by
    by_contra! h
    have hsq := Nat.pow_lt_pow_left h (by decide : 2≠0)
    nlinarith only [Nat.mul_le_mul_left (24*p^2) hsq.le,large,u]
  apply ramified_window p a n hp ram ts
  · nlinarith only [l]
  · have pb : 24≤p^2 := by nlinarith
    nlinarith only [u,Nat.mul_le_mul_right ((p*2^a)^2) pb]

end OMA.PentagonalDensity

namespace OMA.R_oeis_a373421_R1_H2_R1_H2_R2
open OMA.S_oeis_a373421
open OMA.PracticalTailFoundation OMA.PentagonalDensity

/-- The squarefree discriminants left after the finite smooth-modulus search. -/
def H1 : Prop := ∀ n : ℕ, 98000 < n → Squarefree (24*n+1) →
    ¬ (∃ p a b v : ℕ, p.Prime ∧ 5 ≤ p ∧ 4 ≤ a ∧ 2 ≤ b ∧
       let t := 2^a * 3^b
       let z := p*t
       p ≤ t ∧ 3*v < 2*z ∧ 8*z^2 ≤ 3*n ∧ 144*n ≤ 403*z^2 ∧
         polygonal (2*v) ≡ n [MOD z]) → IsRepresentable n

/-- The remaining nonsquarefree discriminants. Every prime whose square divides
    the discriminant must be too large for the explicit ramified estimate. -/
def H2 : Prop := ∀ n : ℕ, 98000 < n → ¬ Squarefree (24*n+1) →
    (∀ p : ℕ, p.Prime → 5 ≤ p → p^2 ∣ 24*n+1 → n < 24*p^4) →
    ¬ (∃ p a b v : ℕ, p.Prime ∧ 5 ≤ p ∧ 4 ≤ a ∧ 2 ≤ b ∧
       let t := 2^a * 3^b
       let z := p*t
       p ≤ t ∧ 3*v < 2*z ∧ 8*z^2 ≤ 3*n ∧ 144*n ≤ 403*z^2 ∧
         polygonal (2*v) ≡ n [MOD z]) → IsRepresentable n

theorem main : H1 → H2 → OMA.R_oeis_a373421_R1_H2_R1.H2 := by
  intro hfree hsq n hn
  classical
  by_cases easy : (∃ p a b v : ℕ, p.Prime ∧ 5 ≤ p ∧ 4 ≤ a ∧ 2 ≤ b ∧
       let t := 2^a * 3^b
       let z := p*t
       p ≤ t ∧ 3*v < 2*z ∧ 8*z^2 ≤ 3*n ∧ 144*n ≤ 403*z^2 ∧
         polygonal (2*v) ≡ n [MOD z])
  · obtain ⟨p,a,b,v,_,hp,ha,hb,pt,space,lo,hi,root⟩ := easy
    let t := 2^a*3^b
    have dt : 144 ∣ t := Nat.mul_dvd_mul (pow_dvd_pow 2 ha) (pow_dvd_pow 3 hb)
    exact root_window (p:=p) (t:=t) (v:=v) (by omega)
      (practical_smooth a b (by omega)) pt (dvd_mul_of_dvd_right dt _) root space lo hi
  · by_cases free : Squarefree (24*n+1)
    · exact hfree n hn free easy
    · by_cases small : ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p^2 ∣ 24*n+1 ∧ 24*p^4 ≤ n
      · obtain ⟨p,pr,hp,ram,large⟩ := small
        letI : Fact (Nat.Prime p) := ⟨pr⟩
        exact ramified_tail p n hp large ram
      · apply hsq n hn free _ easy
        intro p pr hp ram
        by_contra! large
        exact small ⟨p,pr,hp,ram,large⟩

end OMA.R_oeis_a373421_R1_H2_R1_H2_R2
