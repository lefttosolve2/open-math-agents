import OMAStatements.S_oeis_a268690

namespace Proof_S_oeis_a268690

open OMA.S_oeis_a268690 (terms)
open Function Set Filter
open scoped Topology

private def up (x : ℕ) : ℕ := (x + 1) / 2

private def q0 (M n : ℕ) : ℕ := (terms M n).getD 0 0

private lemma q1 (M : ℕ) : q0 M 0 = 1 := rfl

private lemma q2 (M n : ℕ) :
    terms M (n + 1) = q0 M (n + 1) :: terms M n := rfl

private lemma q3 (M n : ℕ) :
    q0 M (n + 1) =
      if up (q0 M n) ∈ terms M n then M * q0 M n else up (q0 M n) := rfl

private lemma q4 {M : ℕ} (hM : 1 < M) (n : ℕ) : 0 < q0 M n := by
  induction n with
  | zero => simp [q1]
  | succ n ih =>
    rw [q3]
    split
    · exact Nat.mul_pos (by omega) ih
    · unfold up
      omega

private lemma q5 (M n : ℕ) : q0 M n ∈ terms M n := by
  cases n with
  | zero => simp [q1, terms]
  | succ n => rw [q2]; exact List.mem_cons_self

private lemma q6 (M : ℕ) {i j : ℕ} (h : i ≤ j) : terms M i ⊆ terms M j := by
  induction j, h using Nat.le_induction with
  | base => exact List.Subset.refl _
  | succ j _ ih =>
    intro x hx
    rw [q2]
    exact List.mem_cons_of_mem _ (ih hx)

private lemma q7 (M n : ℕ) : up (q0 M n) ∈ terms M (n + 1) := by
  by_cases h : up (q0 M n) ∈ terms M n
  · exact q6 M (Nat.le_succ _) h
  · rw [q2, q3, if_neg h]
    exact List.mem_cons_self

private lemma q8 {M n x : ℕ} (h : x ∈ terms M n) :
    up x ∈ terms M (n + 1) := by
  induction n with
  | zero =>
    have hx : x = 1 := by simpa [terms] using h
    subst x
    exact q7 M 0
  | succ n ih =>
    rw [q2] at h
    rcases List.mem_cons.mp h with h | h
    · subst x
      exact q7 M (n + 1)
    · exact q6 M (Nat.le_succ _) (ih h)

private lemma q9 {M n : ℕ} (h : up (q0 M n) ∈ terms M n) :
    ∀ x ∈ terms M n, up x ∈ terms M n := by
  intro x hx
  cases n with
  | zero =>
    have he : x = 1 := by simpa [terms] using hx
    subst x
    exact h
  | succ n =>
    rw [q2] at hx
    rcases List.mem_cons.mp hx with hx | hx
    · simpa [hx] using h
    · exact q8 hx

private lemma qa (x : ℕ) (hx : 0 < x) (k : ℕ) :
    (up^[k]) x = (x - 1) / 2 ^ k + 1 := by
  induction k with
  | zero => simp; omega
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ, ← Nat.div_div_eq_div_mul]
    unfold up
    omega

private def qb (x y : ℕ) : Prop := ∃ k : ℕ, (up^[k]) y = x

private lemma qc (x : ℕ) : qb x x := ⟨0, rfl⟩

private lemma qd {x y : ℕ} (h : qb x (up y)) : qb x y := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + 1, by simpa only [Function.iterate_succ_apply] using hk⟩

private lemma qe {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (k : ℕ) :
    (up^[k]) y = x ↔ 2 ^ k * (x - 1) < y ∧ y ≤ 2 ^ k * x := by
  rw [qa y hy]
  have hp : 0 < (2 : ℕ) ^ k := by positivity
  constructor
  · intro h
    have hlo : x - 1 ≤ (y - 1) / 2 ^ k := by omega
    have hhi : (y - 1) / 2 ^ k < x := by omega
    rw [Nat.le_div_iff_mul_le hp, Nat.mul_comm] at hlo
    rw [Nat.div_lt_iff_lt_mul hp, Nat.mul_comm] at hhi
    omega
  · rintro ⟨hlo, hhi⟩
    have hl : x - 1 ≤ (y - 1) / 2 ^ k := by
      rw [Nat.le_div_iff_mul_le hp, Nat.mul_comm]
      omega
    have hh : (y - 1) / 2 ^ k < x := by
      rw [Nat.div_lt_iff_lt_mul hp, Nat.mul_comm]
      omega
    omega

private lemma qf {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    qb x y ↔ ∃ k : ℕ, 2 ^ k * (x - 1) < y ∧ y ≤ 2 ^ k * x :=
  exists_congr (qe hx hy)

private lemma qg {M x y : ℕ} (hM : 0 < M) (hx : 0 < x) (hy : 0 < y)
    (h : qb (M * x) (M * y)) : qb x y := by
  obtain ⟨k, hlo, hhi⟩ := (qf (Nat.mul_pos hM hx) (Nat.mul_pos hM hy)).mp h
  refine (qf hx hy).mpr ⟨k, ?_, ?_⟩
  · have hsub : M * (x - 1) ≤ M * x - 1 := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      omega
    have h' : M * (2 ^ k * (x - 1)) < M * y := by
      calc
        M * (2 ^ k * (x - 1)) = 2 ^ k * (M * (x - 1)) := by ac_rfl
        _ ≤ 2 ^ k * (M * x - 1) := Nat.mul_le_mul_left _ hsub
        _ < M * y := hlo
    exact Nat.lt_of_mul_lt_mul_left h'
  · apply Nat.le_of_mul_le_mul_left (c := M) _ hM
    calc
      M * y ≤ 2 ^ k * (M * x) := hhi
      _ = M * (2 ^ k * x) := by ac_rfl

private lemma qh {M n x y : ℕ} (hclosed : ∀ z ∈ terms M n, up z ∈ terms M n)
    (hy : y ∈ terms M n) (h : qb x y) : x ∈ terms M n := by
  obtain ⟨k, rfl⟩ := h
  induction k with
  | zero => exact hy
  | succ k ih => rw [Function.iterate_succ_apply']; exact hclosed _ ih

private lemma qi {M : ℕ} (hM : 1 < M) {x : ℕ} (hx : 0 < x)
    (n : ℕ) : (∃ y ∈ terms M n, qb (M * x) y) → ∃ j < n, x ∈ terms M j := by
  intro h
  induction n with
  | zero =>
    obtain ⟨y, hy, h⟩ := h
    have hy' : y = 1 := by simpa [terms] using hy
    subst y
    obtain ⟨k, hk⟩ := h
    rw [qa 1 (by decide)] at hk
    simp at hk
    have hlarge : 1 < M * x := by
      calc
        1 < M := hM
        _ = M * 1 := by simp
        _ ≤ M * x := Nat.mul_le_mul_left _ hx
    omega
  | succ n ih =>
    obtain ⟨y, hy, h⟩ := h
    rw [q2] at hy
    rcases List.mem_cons.mp hy with hy | hy
    · subst y
      rw [q3] at h
      split at h
      next hc =>
        refine ⟨n, Nat.lt_succ_self _, qh (q9 hc) (q5 M n) ?_⟩
        exact qg (by omega) hx (q4 hM n) h
      next hc =>
        obtain ⟨j, hj, hm⟩ := ih ⟨q0 M n, q5 M n, qd h⟩
        exact ⟨j, by omega, hm⟩
    · obtain ⟨j, hj, hm⟩ := ih ⟨y, hy, h⟩
      exact ⟨j, by omega, hm⟩

private lemma qj {M : ℕ} (hM : 1 < M) (n : ℕ) :
    q0 M (n + 1) ∉ terms M n := by
  induction n with
  | zero =>
    rw [q3]
    simp [q1, up, terms]
    omega
  | succ n ih =>
    rw [q3]
    split
    next hc =>
      intro h
      obtain ⟨j, hj, hm⟩ := qi hM (q4 hM (n + 1)) (n + 1)
        ⟨_, h, qc _⟩
      exact ih (q6 M (by omega) hm)
    next hc => exact hc

private lemma qk {M : ℕ} (hM : 1 < M) : Injective (q0 M) := by
  have hne (i j : ℕ) (h : i < j) : q0 M i ≠ q0 M j := by
    cases j with
    | zero => omega
    | succ j =>
      intro he
      exact qj hM j (he ▸ q6 M (by omega) (q5 M i))
  intro i j hij
  rcases lt_trichotomy i j with h | h | h
  · exact (hne i j h hij).elim
  · exact h
  · exact (hne j i h hij.symm).elim

private lemma ql (M n : ℕ) : OMA.S_oeis_a268690.seq M (n + 1) = q0 M n := by
  have hlen (k : ℕ) : (terms M k).length = k + 1 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [q2, ih]
  unfold OMA.S_oeis_a268690.seq
  rw [Nat.add_sub_cancel, q2, List.reverse_cons, List.getD_append]
  · rw [List.getD_reverse n (by rw [hlen]; omega)]
    simp [hlen, q0]
  · rw [List.length_reverse, hlen]
    omega

private abbrev ready (M n : ℕ) : Prop := up (q0 M n) ∈ terms M n

private lemma qm {M n : ℕ} (h : ready M n) :
    q0 M (n + 1) = M * q0 M n := by
  rw [q3, if_pos h]

private lemma qn {M n : ℕ} (h : ¬ ready M n) :
    q0 M (n + 1) = up (q0 M n) := by
  rw [q3, if_neg h]

private lemma qo {M : ℕ} (hM : 1 < M) (n : ℕ) :
    ∃ k, ready M (n + k) := by
  by_contra! h
  have down (k : ℕ) : q0 M (n + k) + k ≤ q0 M n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show n + (k + 1) = n + k + 1 by omega, qn (h k)]
      have hne : q0 M (n + k) ≠ 1 := by
        intro he
        apply h k
        change up (q0 M (n + k)) ∈ terms M (n + k)
        rw [he]
        simpa only [he, show up 1 = 1 by decide] using q5 M (n + k)
      have hp := q4 hM (n + k)
      unfold up
      omega
  have hp := q4 hM (n + q0 M n)
  have h' := down (q0 M n)
  omega

private def wait {M : ℕ} (hM : 1 < M) (n : ℕ) : ℕ :=
  Nat.find (qo hM n)

private lemma qp {M : ℕ} (hM : 1 < M) (n : ℕ) :
    ready M (n + wait hM n) := Nat.find_spec (qo hM n)

private lemma qq {M : ℕ} (hM : 1 < M) (n k : ℕ) (hk : k ≤ wait hM n) :
    (up^[k]) (q0 M n) = q0 M (n + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hnot : ¬ ready M (n + k) :=
      Nat.find_min (qo hM n) (by omega : k < wait hM n)
    rw [Function.iterate_succ_apply', ih (by omega), ← Nat.add_assoc, qn hnot]

private def qr {M : ℕ} (hM : 1 < M) : ℕ → ℕ
  | 0 => 0
  | i + 1 => (qr hM i + 1) + wait hM (qr hM i + 1)

private lemma qs {M : ℕ} (hM : 1 < M) : StrictMono (qr hM) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [qr]
  omega

private lemma qt {M : ℕ} (hM : 1 < M) (n : ℕ) :
    ready M (qr hM n) := by
  cases n with
  | zero => simp [qr, ready, q1, terms, up]
  | succ n => exact qp hM _

private def qu {M : ℕ} (hM : 1 < M) (n : ℕ) : ℕ :=
  q0 M (qr hM n)

private lemma qv {M : ℕ} (hM : 1 < M) (n : ℕ) :
    0 < qu hM n := q4 hM _

private lemma qw {M : ℕ} (hM : 1 < M) :
    Tendsto (qu hM) atTop atTop :=
  ((qk hM).comp (qs hM).injective).nat_tendsto_atTop

private def qx {M : ℕ} (hM : 1 < M) (n : ℕ) : ℕ :=
  wait hM (qr hM n + 1)

private lemma qy {M : ℕ} (hM : 1 < M) (n : ℕ) :
    2 ^ qx hM n * (qu hM (n + 1) - 1) < M * qu hM n ∧
    M * qu hM n ≤ 2 ^ qx hM n * qu hM (n + 1) := by
  have hd : (up^[qx hM n]) (M * qu hM n) = qu hM (n + 1) := by
    simpa only [qu, qx, qr, qm (qt hM n)]
      using qq hM (qr hM n + 1) _ le_rfl
  exact (qe (qv hM (n + 1))
    (Nat.mul_pos (by omega) (qv hM n)) (qx hM n)).mp hd

private abbrev qz := AddCircle (Real.log 2)

private lemma qA : 0 < Real.log 2 := Real.log_pos (by norm_num)

private noncomputable def qB (n : ℕ) : qz := (Real.log (n : ℝ) : qz)

private noncomputable def qC {M : ℕ} (hM : 1 < M) (n : ℕ) : ℝ :=
  ((M : ℝ) * qu hM n / 2 ^ qx hM n) / qu hM (n + 1)

private lemma qD {M : ℕ} (hM : 1 < M) (n : ℕ) :
    1 - (qu hM (n + 1) : ℝ)⁻¹ ≤ qC hM n ∧ qC hM n ≤ 1 := by
  obtain ⟨hlo, hhi⟩ := qy hM n
  have h₁ : 0 < (qu hM (n + 1) : ℝ) := by exact_mod_cast qv hM (n + 1)
  have hdiv : 0 < (2 : ℝ) ^ qx hM n := by positivity
  have hlo' :
      (2 : ℝ) ^ qx hM n * ((qu hM (n + 1) : ℝ) - 1) <
      (M : ℝ) * qu hM n := by
    have he : (↑(qu hM (n + 1) - 1) : ℝ) = (qu hM (n + 1) : ℝ) - 1 :=
      by simp [Nat.cast_sub (qv hM (n + 1))]
    rw [← he]
    exact_mod_cast hlo
  have hhi' :
      (M : ℝ) * qu hM n ≤ (2 : ℝ) ^ qx hM n * qu hM (n + 1) := by
    exact_mod_cast hhi
  unfold qC
  constructor
  · have hin : 1 - (qu hM (n + 1) : ℝ)⁻¹ =
        ((qu hM (n + 1) : ℝ) - 1) / qu hM (n + 1) := by
      field_simp
    rw [hin]
    apply (div_le_div_iff_of_pos_right h₁).2
    exact (le_div_iff₀ hdiv).2 (by simpa only [mul_comm] using hlo'.le)
  · apply (div_le_iff₀ h₁).2
    rw [one_mul]
    exact (div_le_iff₀ hdiv).2 (by simpa only [mul_comm] using hhi')

private lemma qE {M : ℕ} (hM : 1 < M) :
    Tendsto (qC hM) atTop (𝓝 1) := by
  have hb : Tendsto (fun n => (qu hM (n + 1) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((qw hM).comp (tendsto_add_atTop_nat 1))
  have hv : Tendsto (fun n => (qu hM (n + 1) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hb
  have hl : Tendsto (fun n => 1 - (qu hM (n + 1) : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun n => (qD hM n).1) (fun n => (qD hM n).2)

private lemma qF {M : ℕ} (hM : 1 < M) (n : ℕ) :
    qB (qu hM (n + 1)) - qB (qu hM n) =
      (Real.log (M : ℝ) : qz) - (Real.log (qC hM n) : qz) := by
  have hMp : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have h₀ : (qu hM n : ℝ) ≠ 0 := by exact_mod_cast (qv hM n).ne'
  have h₁ : (qu hM (n + 1) : ℝ) ≠ 0 :=
    by exact_mod_cast (qv hM (n + 1)).ne'
  have hp : (2 : ℝ) ^ qx hM n ≠ 0 := by positivity
  have hlog : Real.log (qC hM n) =
      Real.log (M : ℝ) + Real.log (qu hM n : ℝ) -
        (qx hM n : ℝ) * Real.log 2 - Real.log (qu hM (n + 1) : ℝ) := by
    unfold qC
    rw [Real.log_div (div_ne_zero (mul_ne_zero hMp h₀) hp) h₁,
      Real.log_div (mul_ne_zero hMp h₀) hp, Real.log_mul hMp h₀, Real.log_pow]
  have hk : (((qx hM n : ℝ) * Real.log 2) : qz) = 0 := by
    rw [← nsmul_eq_mul, AddCircle.coe_nsmul, AddCircle.coe_period, nsmul_zero]
  unfold qB
  rw [hlog]
  simp only [AddCircle.coe_sub, AddCircle.coe_add, hk]
  abel_nf

private lemma qG {M : ℕ} (hM : 1 < M) :
    Tendsto (fun n => qB (qu hM (n + 1)) - qB (qu hM n))
      atTop (𝓝 (Real.log (M : ℝ) : qz)) := by
  have hlog : Tendsto (fun n => Real.log (qC hM n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp (qE hM)
  have hcoe : Tendsto (fun n => (Real.log (qC hM n) : qz)) atTop (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => (x : qz)) := AddCircle.continuous_mk' _
    simpa only [Function.comp_def, AddCircle.coe_zero] using hc.continuousAt.tendsto.comp hlog
  simp_rw [qF hM]
  simpa using tendsto_const_nhds.sub hcoe

private lemma qH {M : ℕ} (hM : 1 < M) (hnp : ∀ k : ℕ, M ≠ 2 ^ k) :
    DenseRange (fun z : ℤ => z • (Real.log (M : ℝ) : qz)) := by
  let : Fact (0 < Real.log 2) := ⟨qA⟩
  apply AddCircle.denseRange_zsmul_iff.mpr
  by_contra ho
  let b := addOrderOf (Real.log (M : ℝ) : qz)
  have hb : 0 < b := Nat.pos_of_ne_zero ho
  have hzero : b • (Real.log (M : ℝ) : qz) = 0 := addOrderOf_nsmul_eq_zero _
  rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at hzero
  obtain ⟨k, hk⟩ := hzero
  rw [zsmul_eq_mul, nsmul_eq_mul] at hk
  have hM' : 1 < (M : ℝ) := by exact_mod_cast hM
  have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos hM'
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hk' : 0 < (k : ℝ) := (mul_pos_iff_of_pos_right qA).1 (hk ▸ mul_pos hb' hlogM)
  have hkn : 0 ≤ k := by exact_mod_cast hk'.le
  have hkcast : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hkn
  have hpowlog : Real.log ((2 : ℝ) ^ k.toNat) = Real.log ((M : ℝ) ^ b) := by
    rw [Real.log_pow, Real.log_pow, hkcast, hk]
  have hpow : (2 : ℝ) ^ k.toNat = (M : ℝ) ^ b :=
    Real.strictMonoOn_log.injOn (by simp only [mem_Ioi]; positivity)
      (by simp only [mem_Ioi]; positivity) hpowlog
  have hnat : (2 : ℕ) ^ k.toNat = M ^ b := by exact_mod_cast hpow
  have hdvd : M ∣ (2 : ℕ) ^ k.toNat := by
    rw [hnat, show b = (b - 1) + 1 by omega, pow_succ]
    exact dvd_mul_left _ _
  obtain ⟨j, _, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  exact hnp j he

private lemma qI {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [FirstCountableTopology G] [CompactSpace G]
    (f : ℕ → G) (r : G)
    (hstep : Tendsto (fun n => f (n + 1) - f n) atTop (𝓝 r))
    (hdense : DenseRange (fun z : ℤ => z • r)) :
    DenseRange f := by
  let K : Set G := {x | ∃ s : ℕ → ℕ, Tendsto s atTop atTop ∧ Tendsto (f ∘ s) atTop (𝓝 x)}
  obtain ⟨x, s, hs, hlim⟩ := CompactSpace.tendsto_subseq f
  have hx : x ∈ K := ⟨s, hs.injective.nat_tendsto_atTop, hlim⟩
  have hplus {y : G} (hy : y ∈ K) : y + r ∈ K := by
    obtain ⟨t, ht, hty⟩ := hy
    refine ⟨(fun n => t n + 1), (tendsto_add_atTop_nat 1).comp ht, ?_⟩
    have h := hty.add (hstep.comp ht)
    simpa [Function.comp_def, add_sub_cancel] using h
  have hminus {y : G} (hy : y ∈ K) : y - r ∈ K := by
    obtain ⟨t, ht, hty⟩ := hy
    let u := fun n => t n - 1
    have hu : Tendsto u atTop atTop := (tendsto_sub_atTop_nat 1).comp ht
    refine ⟨u, hu, ?_⟩
    apply (hty.sub (hstep.comp hu)).congr'
    filter_upwards [tendsto_atTop.mp ht 1] with n hn
    have he : u n + 1 = t n := by dsimp [u]; omega
    simp [he, sub_sub_cancel]
  have horbit (z : ℤ) : x + z • r ∈ K := by
    induction z using Int.induction_on with
    | zero => simpa using hx
    | succ i ih =>
      simpa only [add_zsmul, one_zsmul, ← add_assoc] using hplus ih
    | pred i ih =>
      simpa only [sub_zsmul, one_zsmul, sub_eq_add_neg, add_zsmul, neg_zsmul, add_assoc]
        using hminus ih
  have htrans : DenseRange (fun z : ℤ => x + z • r) :=
    (show Surjective (fun y : G => x + y) from
      fun y => ⟨y - x, by simp⟩).denseRange.comp hdense (continuous_const.add continuous_id)
  have hK : K ⊆ closure (range f) := by
    rintro y ⟨t, ht, hty⟩
    exact isClosed_closure.mem_of_tendsto hty
      (Eventually.of_forall fun n => subset_closure ⟨t n, rfl⟩)
  have hsub : range (fun z : ℤ => x + z • r) ⊆ closure (range f) := by
    rintro y ⟨z, rfl⟩
    exact hK (horbit z)
  intro y
  exact (isClosed_closure.closure_subset_iff.mpr hsub) (htrans y)

private lemma qJ {M n x : ℕ} (hx : x ∈ terms M n) :
    ∃ k, q0 M k = x := by
  induction n with
  | zero => exact ⟨0, by simpa [terms, q1, eq_comm] using hx⟩
  | succ n ih =>
    rw [q2] at hx
    obtain h | h := List.mem_cons.mp hx
    · exact ⟨n + 1, h.symm⟩
    · exact ih h

private lemma qK {M x y : ℕ} (h : qb x y)
    (hy : ∃ n, q0 M n = y) : ∃ n, q0 M n = x := by
  obtain ⟨k, rfl⟩ := h
  induction k with
  | zero => exact hy
  | succ k ih =>
    obtain ⟨j, hj⟩ := ih
    rw [Function.iterate_succ_apply', ← hj]
    exact qJ (q7 M j)

private lemma qL {x y : ℕ} (hx : 1 < x) (hy : 0 < y) {u : ℝ}
    (hu : u ∈ Ioo (Real.log ((x - 1 : ℕ) : ℝ)) (Real.log (x : ℝ)))
    (he : (u : qz) = qB y) :
    qb x y := by
  have hz : ((Real.log (y : ℝ) - u : ℝ) : qz) = 0 := by
    rw [AddCircle.coe_sub, ← qB, ← he, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff _).mp hz
  have hy' : 0 < (y : ℝ) := by exact_mod_cast hy
  have hx' : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hxsub : 0 < ((x - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < x - 1 by omega)
  have hp : 0 < (2 : ℝ) ^ k := by positivity
  have hlog : Real.log ((y : ℝ) / (2 : ℝ) ^ k) = u := by
    rw [Real.log_div hy'.ne' hp.ne', Real.log_zpow, ← zsmul_eq_mul, hk]
    ring
  have hpos : 0 < (y : ℝ) / (2 : ℝ) ^ k := div_pos hy' hp
  have hlo : ((x - 1 : ℕ) : ℝ) < (y : ℝ) / (2 : ℝ) ^ k := by
    apply (Real.log_lt_log_iff hxsub hpos).mp
    rw [hlog]
    exact hu.1
  have hhi : (y : ℝ) / (2 : ℝ) ^ k < (x : ℝ) := by
    apply (Real.log_lt_log_iff hpos hx').mp
    rw [hlog]
    exact hu.2
  obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast] at hlo hhi
    refine (qf (by omega) hy).mpr ⟨j, ?_, ?_⟩
    · have h := (lt_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ j)).mp hlo
      rw [mul_comm] at h
      exact_mod_cast h
    · have h := (div_lt_iff₀ (by positivity : 0 < (2 : ℝ) ^ j)).mp hhi
      rw [mul_comm] at h
      exact_mod_cast h.le
  · rw [zpow_neg, zpow_natCast, div_inv_eq_mul] at hlo hhi
    have hlo' : x - 1 < y * 2 ^ j := by exact_mod_cast hlo
    have hhi' : y * 2 ^ j < x := by exact_mod_cast hhi
    omega

private lemma qM {M : ℕ} (hM : 1 < M) (hnp : ∀ k : ℕ, M ≠ 2 ^ k)
    {x : ℕ} (hx : 1 ≤ x) : ∃ n, q0 M n = x := by
  let : Fact (0 < Real.log 2) := ⟨qA⟩
  rcases eq_or_lt_of_le hx with rfl | hx'
  · exact ⟨0, q1 M⟩
  have hdense : DenseRange (fun n => qB (qu hM n)) :=
    qI _ _ (qG hM) (qH hM hnp)
  let U : Set qz := (fun u : ℝ => (u : qz)) ''
    Ioo (Real.log ((x - 1 : ℕ) : ℝ)) (Real.log (x : ℝ))
  have hU : IsOpen U := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hne : U.Nonempty := by
    apply Set.Nonempty.image
    apply nonempty_Ioo.mpr
    apply Real.log_lt_log
    · exact_mod_cast (show 0 < x - 1 by omega)
    · exact_mod_cast (show x - 1 < x by omega)
  obtain ⟨n, u, hu, he⟩ := hdense.exists_mem_open hU hne
  exact qK (qL hx' (qv hM n) hu he)
    ⟨qr hM n, rfl⟩

private lemma qN {M : ℕ} (hM : 1 < M) (hnp : ∀ k : ℕ, M ≠ 2 ^ k) :
    BijOn (OMA.S_oeis_a268690.seq M) {n : ℕ | 1 ≤ n} {x : ℕ | 1 ≤ x} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (n | n) hn
    · exact (Nat.not_succ_le_zero _ hn).elim
    · rw [ql]
      exact q4 hM n
  · rintro (i | i) hi (j | j) hj he
    · exact (Nat.not_succ_le_zero _ hi).elim
    · exact (Nat.not_succ_le_zero _ hi).elim
    · exact (Nat.not_succ_le_zero _ hj).elim
    · rw [ql, ql] at he
      exact congrArg Nat.succ (qk hM he)
  · intro x hx
    obtain ⟨n, hn⟩ := qM hM hnp hx
    exact ⟨n + 1, Nat.succ_pos _, (ql M n).trans hn⟩

end Proof_S_oeis_a268690

theorem OMA.solution : type_of% @OMA.S_oeis_a268690.main := by
  refine ⟨Proof_S_oeis_a268690.qN (M := 5) (by decide) ?_, fun M =>
    Proof_S_oeis_a268690.qN (M := M)⟩
  intro n
  cases n with
  | zero => decide
  | succ n =>
    rw [pow_succ]
    omega
