import OMAStatements.S_mo_303923
import Mathlib
-- Credit: @pankajarm
open Filter Finset Nat

namespace OMA.X180w1B

theorem fd_step (g : ℤ → ℤ) (k : ℕ) (y : ℤ) :
    (fwdDiff (1 : ℤ))^[k + 1] g y =
      (fwdDiff (1 : ℤ))^[k] g (y + 1) - (fwdDiff (1 : ℤ))^[k] g y := by
  rw [Function.iterate_succ_apply']
  rfl

theorem fd_mul (g : ℤ → ℤ) (n : ℕ) (x : ℤ) :
    (fwdDiff (1 : ℤ))^[n + 1] (fun r => r * g r) x =
      (x + n + 1) * (fwdDiff (1 : ℤ))^[n + 1] g x + (n + 1) * (fwdDiff (1 : ℤ))^[n] g x := by
  induction n generalizing x with
  | zero =>
    simp only [zero_add, Function.iterate_one, Function.iterate_zero, id_eq, fwdDiff,
      Nat.cast_zero]
    ring
  | succ n ih =>
    rw [fd_step (fun r => r * g r) (n + 1), ih, ih, fd_step g (n + 1)]
    have e := fd_step g n x
    push_cast
    linear_combination (-((n : ℤ) + 1)) * e

theorem A_eq (i n : ℕ) :
    (fwdDiff (1 : ℤ))^[n] (fun r : ℤ => r ^ i) 0 = ((n ! * stirlingSecond i n : ℕ) : ℤ) := by
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => simp
    | succ n =>
      rw [fwdDiff_iter_pow_eq_zero_of_lt (Nat.succ_pos n)]
      simp
  | succ i ih =>
    cases n with
    | zero => simp
    | succ n =>
      have h : (fun r : ℤ => r ^ (i + 1)) = fun r => r * r ^ i := by
        ext r; ring
      rw [h, fd_mul, ih, ih, stirlingSecond_succ_succ, factorial_succ]
      push_cast
      ring

theorem combo {R : Type} [CommRing R] (c : ℕ → R) (l n : ℕ) :
    ∑ k ∈ range (n + 1), ((-1 : ℤ) ^ (n - k) * n.choose k) •
        ∑ i ∈ range l, c i * (k : R) ^ i =
      ∑ i ∈ range l, c i * ((n ! * stirlingSecond i n : ℕ) : R) := by
  have h : ∀ i, ((n ! * stirlingSecond i n : ℕ) : R) =
      (((fwdDiff (1 : ℤ))^[n] (fun r : ℤ => r ^ i) 0 : ℤ) : R) := by
    intro i; rw [A_eq]; push_cast; rfl
  simp_rw [h, fwdDiff_iter_eq_sum_shift, zero_add, nsmul_eq_mul, mul_one, smul_eq_mul,
    zsmul_eq_mul, Finset.mul_sum]
  push_cast
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem cancel_pow {R : Type} [CommRing R] (p : ℕ)
    (hinj : Function.Injective (fun z : R => (p : R) * z)) (v : ℕ) {y z : R}
    (h : (p : R) ^ v * y = (p : R) ^ v * z) : y = z := by
  induction v with
  | zero => simpa using h
  | succ v ih =>
    apply ih
    apply hinj
    simp only
    calc (p : R) * ((p : R) ^ v * y) = (p : R) ^ (v + 1) * y := by ring
      _ = (p : R) ^ (v + 1) * z := h
      _ = (p : R) * ((p : R) ^ v * z) := by ring

theorem dvd_cancel {R : Type} [CommRing R] (p : ℕ)
    (hinj : Function.Injective (fun z : R => (p : R) * z)) (M v : ℕ) {y : R}
    (h : (p : R) ^ (M + v) ∣ (p : R) ^ v * y) : (p : R) ^ M ∣ y := by
  obtain ⟨w, hw⟩ := h
  refine ⟨w, cancel_pow p hinj v ?_⟩
  rw [hw]; ring

theorem unit_ordCompl (p : ℕ) [hp : Fact p.Prime] {R : Type} [CommRing R]
    (ι : ℤ_[p] →+* R) (n : ℕ) : IsUnit ((ordCompl[p] (n !) : ℕ) : R) := by
  have h : IsUnit ((ordCompl[p] (n !) : ℕ) : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact Nat.coprime_ordCompl hp.out (factorial_ne_zero n)
  have := h.map ι
  rwa [map_natCast] at this

theorem stage2 (p : ℕ) [hp : Fact p.Prime] {R : Type} [CommRing R] (ι : ℤ_[p] →+* R)
    (hinj : Function.Injective (fun z : R => (p : R) * z)) (c : ℕ → R)
    (hv : ∀ (m k : ℕ), ∀ᶠ l in atTop, (p : R) ^ m ∣ ∑ i ∈ range l, c i * (k : R) ^ i)
    (n M : ℕ) :
    ∀ᶠ l in atTop, (p : R) ^ M ∣ ∑ i ∈ range l, c i * (stirlingSecond i n : R) := by
  set v := (n !).factorization p
  have hall : ∀ᶠ l in atTop, ∀ k ∈ range (n + 1),
      (p : R) ^ (M + v) ∣ ∑ i ∈ range l, c i * (k : R) ^ i :=
    (Filter.eventually_all_finset _).2 fun k _ => hv (M + v) k
  filter_upwards [hall] with l hl
  have h1 : (p : R) ^ (M + v) ∣ ∑ i ∈ range l, c i * ((n ! * stirlingSecond i n : ℕ) : R) := by
    rw [← combo]
    refine Finset.dvd_sum fun k hk => ?_
    rw [zsmul_eq_mul]
    exact (hl k hk).mul_left _
  have h2 : ∑ i ∈ range l, c i * ((n ! * stirlingSecond i n : ℕ) : R) =
      (p : R) ^ v * (((ordCompl[p] (n !) : ℕ) : R) *
        ∑ i ∈ range l, c i * (stirlingSecond i n : R)) := by
    have e : ((n ! : ℕ) : R) = (p : R) ^ v * ((ordCompl[p] (n !) : ℕ) : R) := by
      rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.ordProj_mul_ordCompl_eq_self]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.cast_mul, e]
    ring
  rw [h2] at h1
  have h3 := dvd_cancel p hinj M v h1
  exact (unit_ordCompl p ι n).dvd_mul_left.1 h3

theorem key (p : ℕ) [hp : Fact p.Prime] {R : Type} [CommRing R] (ι : ℤ_[p] →+* R)
    (hinj : Function.Injective (fun z : R => (p : R) * z)) (c : ℕ → R)
    (hc : ∀ m, ∀ᶠ i in atTop, (p : R) ^ m ∣ c i)
    (hv : ∀ (m k : ℕ), ∀ᶠ l in atTop, (p : R) ^ m ∣ ∑ i ∈ range l, c i * (k : R) ^ i)
    (M n : ℕ) : (p : R) ^ M ∣ c n := by
  obtain ⟨D, hD⟩ := Filter.eventually_atTop.1 (hc M)
  have claim : ∀ j n, D ≤ n + j → (p : R) ^ M ∣ c n := by
    intro j
    induction j with
    | zero => intro n hn; exact hD n (by omega)
    | succ j ih =>
      intro n hn
      have hgt : ∀ i, n < i → (p : R) ^ M ∣ c i := fun i hi => ih i (by omega)
      obtain ⟨l, hl⟩ := ((stage2 p ι hinj c hv n M).and
        (Filter.eventually_gt_atTop n)).exists
      have hmem : n ∈ range l := Finset.mem_range.2 hl.2
      have hs := hl.1
      rw [← Finset.add_sum_erase _ _ hmem, stirlingSecond_self] at hs
      have hrest : (p : R) ^ M ∣ ∑ i ∈ (range l).erase n, c i * (stirlingSecond i n : R) := by
        refine Finset.dvd_sum fun i hi => ?_
        rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hi) with h | h
        · rw [stirlingSecond_eq_zero_of_lt h]; simp
        · exact (hgt i h).mul_right _
      have := (dvd_add_left hrest).1 hs
      simpa using this
  exact claim D n (by omega)

theorem pow_eq_zero_cancel {R : Type} [CommRing R] (p : ℕ)
    (hinj : Function.Injective (fun z : R => (p : R) * z)) (v : ℕ) {y : R}
    (h : (p : R) ^ v * y = 0) : y = 0 :=
  cancel_pow p hinj v (by rw [h, mul_zero])

theorem unit_one_add (p : ℕ) [hp : Fact p.Prime] (N k : ℕ) :
    IsUnit (1 + (p : ℤ_[p]) ^ N * p * k) := by
  have h := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (-((p : ℤ_[p]) ^ N * p * k)) ?_
  · simpa [sub_eq_add_neg] using h
  · rw [PadicInt.mem_nonunits, norm_neg]
    have hp1 : ‖(p : ℤ_[p])‖ < 1 := (PadicInt.norm_lt_one_iff_dvd _).2 dvd_rfl
    have : (p : ℤ_[p]) ^ N * p * k = ((p : ℤ_[p]) ^ N * k) * p := by ring
    rw [this]
    exact PadicInt.norm_lt_one_mul hp1

end OMA.X180w1B

open OMA.X180w1B in
theorem OMA.solution : type_of% @OMA.S_mo_303923.main := by
  intro p _ R _ ι β N hβ hsep hinj F G a hexp
  obtain ⟨β', hβ'⟩ := hβ
  constructor
  · intro hFG
    have ha : ∀ u i, a u i = 0 := by
      intro u
      have hc0 : ∀ m, ∀ᶠ i in atTop, (p : R) ^ m ∣ a u i := by
        intro m
        obtain ⟨L, hL⟩ := hexp R hsep (RingHom.id R) u 1 m
        rw [Filter.eventually_atTop]
        refine ⟨L, fun i hi => ?_⟩
        have h1 := hL i hi
        have h2 := hL (i + 1) (by omega)
        simp only [one_pow, mul_one, Finset.sum_range_succ] at h1 h2
        have := dvd_sub h1 h2
        have e : ∀ X Y Z W : R, (X - Y - Z) - (X - Y - (Z + W)) = W := by intros; ring
        rwa [e] at this
      set c : ℕ → R := fun i => a u i * (β' * p) ^ i with hcdef
      have hc : ∀ m, ∀ᶠ i in atTop, (p : R) ^ m ∣ c i := by
        intro m
        filter_upwards [hc0 m] with i hi
        exact hi.mul_right _
      have hv : ∀ (m k : ℕ), ∀ᶠ l in atTop,
          (p : R) ^ m ∣ ∑ i ∈ Finset.range l, c i * (k : R) ^ i := by
        intro m k
        obtain ⟨L, hL⟩ := hexp R hsep (RingHom.id R) u (β' * p * k) m
        rw [Filter.eventually_atTop]
        refine ⟨L, fun l hl => ?_⟩
        have h1 := hL l hl
        set u1 : ℤ_[p]ˣ := (unit_one_add p N k).unit
        have ht : RingHom.id R (ι u) * (1 + RingHom.id R β * (β' * p * k)) =
            ι ((u * u1 : ℤ_[p]ˣ) : ℤ_[p]) := by
          simp only [RingHom.id_apply, Units.val_mul, u1, IsUnit.unit_spec, map_mul, map_add,
            map_one, map_pow, map_natCast]
          rw [hβ']
          ring
        dsimp only at h1
        rw [ht, hFG (u * u1), sub_self, zero_sub, dvd_neg] at h1
        simp only [RingHom.id_apply] at h1
        have e : ∑ i ∈ Finset.range l, a u i * (β' * p * k) ^ i =
            ∑ i ∈ Finset.range l, c i * (k : R) ^ i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [hcdef]
          ring
        rwa [e] at h1
      intro n
      have hcn : c n = 0 := hsep _ fun M => key p ι hinj c hc hv M n
      have h2 : (p : R) ^ ((N + 1) * n) * a u n = 0 := by
        have : (p : R) ^ ((N + 1) * n) * a u n = β ^ n * c n := by
          simp only [hcdef]
          rw [pow_mul, pow_succ, hβ']
          ring
        rw [this, hcn, mul_zero]
      exact pow_eq_zero_cancel p hinj _ h2
    refine ⟨ha, ?_⟩
    rintro S _ hS phi t ⟨u, x, rfl⟩
    apply sub_eq_zero.1
    apply hS
    intro m
    obtain ⟨L, hL⟩ := hexp S hS phi u x m
    have := hL L le_rfl
    simpa [ha] using this
  · rintro ⟨_, hall⟩ u
    exact hall R hsep (RingHom.id R) (ι u) ⟨u, 0, by simp⟩
