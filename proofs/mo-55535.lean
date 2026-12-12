import OMAStatements.S_mo_55535
import Mathlib.MeasureTheory.Covering.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Int.Interval
open OMA.S_mo_55535 Finset Filter MeasureTheory Metric
open scoped Topology
namespace Pixel

lemma basic {n : ℕ} (a b : ℝ) {z : ℕ × ℕ} (hz : z ∈ pairs n) :
    bound a b (-1) z < a ∧ a < bound a b 1 z := by
  have hij := (mem_filter.mp hz).2
  have hd : (0 : ℝ) < ↑(z.2 - z.1) := by exact_mod_cast Nat.sub_pos_of_lt hij
  unfold bound
  rw [div_lt_iff₀ hd, lt_div_iff₀ hd, Nat.cast_sub hij.le]
  unfold digit
  push_cast
  have diff (t : ℝ) := And.intro (Int.floor_le t) (Int.lt_floor_add_one t)
  have hi := diff (z.1 * a + b + 1/2)
  have hj := diff (z.2 * a + b + 1/2)
  constructor <;> nlinarith

lemma sep {n q d : ℕ} (m p : ℤ) (hd : 0 < d) (hn : d ≤ n) (hq : 0 < q)
    (h : (p : ℝ)/q < (m : ℝ)/d) :
    1 ≤ n * (q : ℝ) * ((m : ℝ)/d - p/q) := by
  have hd' : (0 : ℝ) < d := by positivity
  have hq' : (0 : ℝ) < q := by positivity
  have h1 : p*d < m*(q : ℤ) := by
    exact_mod_cast (div_lt_div_iff₀ hq' hd').mp h
  have h2 : (1 : ℝ) ≤ (m : ℝ)*q - p*d := by exact_mod_cast (show (1:ℤ) ≤ m*q - p*d by omega)
  calc
    _ ≤ (d : ℝ) * q * ((m : ℝ)/d - p/q) := by
      convert h2 using 1
      field_simp

    _ ≤ _ := by gcongr

lemma pairProps {n : ℕ} {z : ℕ × ℕ} (hz : z ∈ pairs n) :
    0 < z.2 - z.1 ∧ z.2 - z.1 ≤ n := by
  simp [pairs] at hz
  omega

lemma spike (a b : ℝ) (n q : ℕ) (p : ℤ) (hn : 2 ≤ n) (hq : 0 < q)
    (ha : |a - p / (q : ℝ)| * (n * (q : ℝ)) < 1) :
    1 ≤ n * (q : ℝ) * width n a b := by
  have hs : (pairs n).Nonempty := ⟨(1,2), by simp [pairs]; omega⟩
  obtain ⟨u,hu,eu⟩ := (pairs n).exists_mem_eq_inf' hs (bound a b 1)
  obtain ⟨l,hl,el⟩ := (pairs n).exists_mem_eq_sup' hs (bound a b (-1))
  rw [width, dif_pos hs, eu, el]
  let r := (p : ℝ) / q
  let w := n * (q : ℝ)
  have wp : 0 ≤ w := by unfold w; positivity
  have small : w * |a-r| < 1 := by rw [mul_comm]; exact ha
  have upper (c : ℤ) {z} (hz : z ∈ pairs n) (h : r < bound a b c z) :
      1 ≤ w * (bound a b c z - r) :=
    sep _ p (pairProps hz).1 (pairProps hz).2 hq h
  have lower (c : ℤ) {z} (hz : z ∈ pairs n) (h : bound a b c z < r) :
      1 ≤ w * (r - bound a b c z) := by
    let m := digit a b z.2 - digit a b z.1 + c
    have e : (-p : ℤ)/(q : ℝ) < (-m : ℤ)/(↑(z.2-z.1) : ℝ) := by
      rw [Int.cast_neg, Int.cast_neg, neg_div, neg_div, neg_lt_neg_iff]
      exact h
    have hh := sep (-m) (-p) (pairProps hz).1 (pairProps hz).2 hq e
    rw [Int.cast_neg, Int.cast_neg, neg_div, neg_div, neg_sub_neg] at hh
    exact hh
  have hL := (basic a b hl).1
  have hU := (basic a b hu).2
  have hrl : bound a b (-1) l ≤ r := by
    by_contra! h
    exact small.not_ge ((upper _ hl h).trans
      (mul_le_mul_of_nonneg_left (by linarith [le_abs_self (a-r)]) wp))
  have hru : r ≤ bound a b 1 u := by
    by_contra! h
    exact small.not_ge ((lower _ hu h).trans
      (mul_le_mul_of_nonneg_left (by linarith [neg_le_abs (a-r)]) wp))
  rcases lt_or_ge a r with h|h
  · exact (lower _ hl (hL.trans h)).trans
      (mul_le_mul_of_nonneg_left (by linarith) wp)
  · exact (upper _ hu (h.trans_lt hU)).trans
      (mul_le_mul_of_nonneg_left (by linarith) wp)


def grid (k : ℕ) : Set ℝ := Set.range fun p : ℤ => (p : ℝ)/k
noncomputable def rad (k : ℕ) : ℝ := 1/(k : ℝ)^2

lemma grid_mem {a : ℝ} (k : ℕ) (hk : 0 < k) (p : ℤ)
    (h : (k : ℝ)*|k*a-p| < 1) : a ∈ thickening (rad k) (grid k) := by
  refine mem_thickening_iff.mpr ⟨_, ⟨p,rfl⟩, ?_⟩
  rw [Real.dist_eq, rad, lt_div_iff₀ (by positivity)]
  have eq : |a - p/(k:ℝ)| * (k:ℝ)^2 = (k:ℝ)*|k*a-p| := by
    have e : |a - p/(k:ℝ)| * k = |k*a-p| := by
      calc
        _ = |(a-p/(k:ℝ))*k| := by rw [abs_mul, abs_of_pos (show (0:ℝ)<k by positivity)]
        _ = _ := by rw [sub_mul, div_mul_cancel₀ _ (by positivity), mul_comm a]
    rw [sq, ← mul_assoc, e, mul_comm]
  exact eq.trans_lt h

lemma full (a : ℝ) :
    a ∈ limsup (fun k => thickening (rad k) (grid k)) atTop := by
  rw [mem_limsup_iff_frequently_mem, frequently_atTop]
  intro N
  let m := N + 1
  have hm : 0 < m := Nat.succ_pos _
  obtain ⟨k,hk,hk',h⟩ := Real.exists_nat_abs_mul_sub_round_le a
    (show 0 < m^3 by positivity)
  let p := round (k*a)
  by_cases hnk : N ≤ k
  · refine ⟨k,hnk,grid_mem k hk p ?_⟩
    have he : (k:ℝ) ≤ (m:ℝ)^3 := by exact_mod_cast hk'
    push_cast at h
    calc
      _ ≤ (k:ℝ)*(1/((m:ℝ)^3+1)) := by gcongr
      _ < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; linarith
  · have km : k ≤ m := by unfold m; omega
    have km' : (k:ℝ) ≤ m := by exact_mod_cast km
    refine ⟨m*k, le_trans (Nat.le_succ N) (Nat.le_mul_of_pos_right m hk),
      grid_mem _ (by positivity) ((m:ℤ)*p) ?_⟩
    push_cast
    rw [mul_assoc (m:ℝ) (k:ℝ) a, ← mul_sub, abs_mul, abs_of_pos (show (0:ℝ) < m by positivity)]
    calc
      _ = ((m:ℝ)^2*k)*|k*a-p| := by ring
      _ ≤ ((m:ℝ)^2*k)*(1/((m:ℝ)^3+1)) := by push_cast at h; gcongr
      _ < 1 := by
        rw [mul_one_div, div_lt_one (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left km' (sq_nonneg (m:ℝ))]


lemma shrunk (D : ℕ) (hD : 0 < D) :
    ∀ᵐ a : ℝ, ∃ᶠ k in atTop, a ∈ thickening ((1 / (D:ℝ)) * rad k) (grid k) := by
  have ht : Tendsto rad atTop (𝓝 0) := by
    unfold rad
    simpa [div_pow] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
  have he := blimsup_thickening_mul_ae_eq (volume : Measure ℝ)
    (fun _ => True) grid (show (0:ℝ) < 1/D by positivity) rad ht
  rw [blimsup_true, blimsup_true] at he
  filter_upwards [he] with a ha
  exact mem_limsup_iff_frequently_mem.mp (ha.mpr (full a))

lemma spikes (M : ℕ) :
    ∀ᵐ a : ℝ, ∃ᶠ n : ℕ in atTop, ∀ b : ℝ, M < (n:ℝ)^2 * width n a b := by
  let D := M+2
  have hd : 0 < D := by unfold D; omega
  filter_upwards [shrunk D hd] with a ha
  rw [frequently_atTop] at ha ⊢
  intro N
  obtain ⟨k,hk,h⟩ := ha (N+1)
  have hk' : 0 < k := by omega
  obtain ⟨_, ⟨p,rfl⟩, hh⟩ := mem_thickening_iff.mp h
  rw [Real.dist_eq, rad, one_div_mul_one_div, lt_div_iff₀ (by positivity)] at hh
  have he : |a - (p:ℝ)/k| * (↑(D*k) * (k:ℝ)) < 1 := by
    push_cast
    rwa [mul_assoc, ← sq]
  have hN : D ≤ D*k := Nat.le_mul_of_pos_right _ hk'
  refine ⟨D*k, le_trans (by omega : N ≤ k) (Nat.le_mul_of_pos_left _ hd), fun b => ?_⟩
  have hw := spike a b (D*k) k p (by unfold D at *; omega) hk' he
  calc
    (M:ℝ) < D := by exact_mod_cast (by unfold D; omega : M < D)
    _ ≤ D * (↑(D*k) * (k:ℝ) * width (D*k) a b) := le_mul_of_one_le_right (by positivity) hw
    _ = _ := by push_cast; ring

noncomputable def residue (a b : ℝ) (p : ℤ) (q i : ℕ) : ℤ :=
  q * digit a b i - p*i
noncomputable def offset (a b : ℝ) (i : ℕ) : ℝ := digit a b i - i*a

lemma block (a b : ℝ) (p : ℤ) (q u : ℕ) (hq : 0 < q)
    (hc : IsCoprime p (q:ℤ)) (ha : q*|q*a-p| ≤ 1) :
    ∃ i ∈ Ico u (u+q), ∃ j ∈ Ico u (u+q),
      (q:ℝ)-2 ≤ q*(offset a b i - offset a b j) := by
  let S := Ico u (u+q)
  let r := residue a b p q
  have hs : S.Nonempty := ⟨u, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have inj : Set.InjOn r S := by
    intro i hi j hj e
    have hdiv : (q:ℤ) ∣ p*((i:ℤ)-j) := by
      refine ⟨digit a b i - digit a b j, ?_⟩
      change (q:ℤ)*digit a b i-p*i = (q:ℤ)*digit a b j-p*j at e
      rw [mul_sub, mul_sub]
      linarith
    have dv := hc.symm.dvd_of_dvd_mul_left hdiv
    have bi := mem_Ico.mp hi
    have bj := mem_Ico.mp hj
    have ht : |(i:ℤ)-j| < q := abs_lt.mpr ⟨by omega,by omega⟩
    by_contra h
    have hh : |(i:ℤ)-j| ≠ 0 := abs_ne_zero.mpr (by omega)
    exact ht.not_ge (Int.le_of_dvd (lt_of_le_of_ne (abs_nonneg _) hh.symm) ((dvd_abs _ _).mpr dv))
  obtain ⟨i,hi,ei⟩ := S.exists_mem_eq_sup' hs r
  obtain ⟨j,hj,ej⟩ := S.exists_mem_eq_inf' hs r
  have hsub : S.image r ⊆ Icc (r j) (r i) := by
    rw [← ei, ← ej]
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr ⟨inf'_le r hk, le_sup' r hk⟩
  have hcard := Finset.card_le_card hsub
  rw [card_image_of_injOn inj, Int.card_Icc] at hcard
  have hqS : S.card = q := by simp [S]
  have hr : (q:ℤ) - 1 ≤ r i - r j := by omega
  have hr' : (q:ℝ) - 1 ≤ (r i : ℝ) - r j := by exact_mod_cast hr
  have bi := mem_Ico.mp hi
  have bj := mem_Ico.mp hj
  have bd : |(i:ℝ)-j| ≤ q := by
    rw [abs_le]
    constructor
    · have he : (j:ℝ) ≤ i + (q:ℝ) := by exact_mod_cast (by omega : j ≤ i+q)
      linarith
    · have he : (i:ℝ) ≤ j + (q:ℝ) := by exact_mod_cast (by omega : i ≤ j+q)
      linarith
  have err : ((i:ℝ)-j)*(q*a-p) ≤ 1 := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right bd (abs_nonneg _)).trans ha
  refine ⟨i,hi,j,hj,?_⟩
  simp only [r,residue,Int.cast_sub,Int.cast_mul,Int.cast_natCast] at hr'
  unfold offset
  linarith


lemma wide {n q i j : ℕ} (hn : 4*q ≤ n) (hq : 0 < q)
    (hi : i ∈ Ico 1 (1+q)) (hj : j ∈ Ico (n-q+1) (n-q+1+q)) :
    (i,j) ∈ pairs n ∧ (n:ℝ) ≤ 2*((j:ℝ)-i) := by
  rw [mem_Ico] at hi hj
  constructor
  · simp [pairs]; omega
  · have hh : (n:ℝ)+2*i ≤ 2*(j:ℝ) := by exact_mod_cast (by omega : n+2*i ≤ 2*j)
    linarith

lemma bounds (a b : ℝ) {n : ℕ} (hs : (pairs n).Nonempty)
    {i j : ℕ} (hij : (i,j) ∈ pairs n) (hd : (n:ℝ) ≤ 2*((j:ℝ)-i)) :
    n*((pairs n).inf' hs (bound a b 1) - a) ≤ 2*(1+offset a b j-offset a b i) ∧
    n*(a - (pairs n).sup' hs (bound a b (-1))) ≤ 2*(1+offset a b i-offset a b j) := by
  have hp : i < j := (mem_filter.mp hij).2
  have hd' : (0:ℝ) < j - (i:ℝ) := sub_pos.mpr (by exact_mod_cast hp)
  obtain ⟨x,hx,ex⟩ := (pairs n).exists_mem_eq_inf' hs (bound a b 1)
  obtain ⟨y,hy,ey⟩ := (pairs n).exists_mem_eq_sup' hs (bound a b (-1))
  have hlu : a < (pairs n).inf' hs (bound a b 1) := ex.symm ▸ (basic a b hx).2
  have hll : (pairs n).sup' hs (bound a b (-1)) < a := ey.symm ▸ (basic a b hy).1
  have hu : (pairs n).inf' hs (bound a b 1) ≤ bound a b 1 (i,j) := inf'_le _ hij
  have hl : bound a b (-1) (i,j) ≤ (pairs n).sup' hs (bound a b (-1)) := le_sup' _ hij
  simp only [bound, Nat.cast_sub hp.le, Int.cast_add, Int.cast_sub, Int.cast_neg,
    Int.cast_one] at hu hl
  rw [le_div_iff₀ hd'] at hu
  rw [div_le_iff₀ hd'] at hl
  unfold offset
  constructor
  · refine (mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hlu.le)).trans ?_
    linarith
  · refine (mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hll.le)).trans ?_
    linarith

lemma upper (a b : ℝ) (p : ℤ) (n q : ℕ) (hq : 0 < q)
    (hn : 4*q ≤ n) (hc : IsCoprime p (q:ℤ)) (ha : q*|q*a-p| ≤ 1) :
    n * (q:ℝ) * width n a b ≤ 8 := by
  obtain ⟨i,hi,j,hj,he⟩ := block a b p q 1 hq hc ha
  obtain ⟨u,hu,v,hv,hl⟩ := block a b p q (n-q+1) hq hc ha
  obtain ⟨hiv,div'⟩ := wide hn hq hi hv
  obtain ⟨hju,dju⟩ := wide hn hq hj hu
  have hs : (pairs n).Nonempty := ⟨_,hiv⟩
  have h1 := (bounds a b hs hiv div').1
  have h2 := (bounds a b hs hju dju).2
  rw [width, dif_pos hs]
  linarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Nat.cast_nonneg (α := ℝ) q)]


lemma close (a : ℝ) (q : ℕ) (p : ℤ) (hq : 0 < q) :
    |a - (p:ℝ)/q| * q = |q*a-p| := by
  calc
    _ = |(a-p/(q:ℝ))*q| := by rw [abs_mul, abs_of_pos (show (0:ℝ)<q by positivity)]
    _ = _ := by rw [sub_mul, div_mul_cancel₀ _ (by positivity), mul_comm a]

lemma chooseQ (a : ℝ) (n : ℕ) (hn : 4 ≤ n) :
    ∃ (q : ℕ) (p : ℤ), 0 < q ∧ 4*q ≤ n ∧
      n * |q*a-p| ≤ 4 ∧ ∀ b : ℝ, n * (q : ℝ) * width n a b ≤ 8 := by
  let m := n / 4
  have hm : 0 < m := by unfold m; omega
  obtain ⟨r, hr, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le a hm
  have e : (r:ℝ) = (r.num:ℝ)/r.den := Rat.cast_def r
  rw [e, le_div_iff₀ (by positivity), mul_comm ((m:ℝ)+1), ← mul_assoc, close a _ _ r.pos] at hr
  have hq : 4*r.den ≤ n := by unfold m at *; omega
  refine ⟨r.den,r.num,r.pos,hq,?_,fun b => upper a b r.num n r.den r.pos hq r.isCoprime_num_den ?_⟩
  · have h4 : (n:ℝ) ≤ 4*((m:ℝ)+1) := by exact_mod_cast (by unfold m; omega : n ≤ 4*(m+1))
    linarith [mul_le_mul_of_nonneg_right h4 (abs_nonneg ((r.den:ℝ)*a-r.num))]
  · have hle : (r.den:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast Nat.le_succ_of_le hden
    exact (mul_le_mul_of_nonneg_right hle (abs_nonneg _)).trans (by rw [mul_comm]; exact hr)

lemma uniform (a b : ℝ) :
    (∃ C : ℝ, ∀ n : ℕ, 4 ≤ n → (n:ℝ)^2 * width n a b ≤ C) ↔
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) (p : ℤ), 0 < q → c ≤ (q:ℝ) * |q*a-p| := by
  constructor
  · rintro ⟨C,hC⟩
    obtain ⟨D,hD⟩ := exists_nat_gt (max C 4)
    have hd : 4 ≤ D := by exact_mod_cast (le_max_right C (4:ℝ)).trans hD.le
    have hd' : 0 < D := by omega
    refine ⟨1/D,by positivity,fun q p hq => ?_⟩
    by_contra! h
    rw [lt_div_iff₀ (by positivity)] at h
    have h4 : 4 ≤ D*q := hd.trans (Nat.le_mul_of_pos_right D hq)
    have hs := spike a b (D*q) q p (by omega) hq (by
      push_cast
      rw [mul_comm ((D:ℝ)*q), ← mul_assoc, close a _ _ hq]
      linarith)
    have hu : (D:ℝ) ≤ C := by
      apply le_trans _ (hC _ h4)
      calc
        _ ≤ (D:ℝ) * (↑(D*q) * (q:ℝ) * width (D*q) a b) :=
          le_mul_of_one_le_right (by positivity) hs
        _ = _ := by push_cast; ring
    exact hD.not_ge (hu.trans (le_max_left _ _))
  · rintro ⟨c,hc,hd⟩
    refine ⟨32/c,fun n hn => ?_⟩
    obtain ⟨q,p,hq,_,ha,hw⟩ := chooseQ a n hn
    have he : (n:ℝ)*c ≤ 4*q := by
      linarith [mul_le_mul_of_nonneg_left (hd q p hq) (Nat.cast_nonneg (α := ℝ) n),
        mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) q)]
    rw [le_div_iff₀ hc]
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<q by positivity)
    linarith [mul_le_mul_of_nonneg_left (hw b) (mul_nonneg (Nat.cast_nonneg n) hc.le),
      mul_le_mul_of_nonneg_right he (show (0:ℝ) ≤ 8 by norm_num)]
end Pixel

theorem OMA.solution : type_of% @OMA.S_mo_55535.main := by
  exact ⟨Pixel.spike, ae_all_iff.mpr Pixel.spikes, Pixel.chooseQ, Pixel.uniform⟩


