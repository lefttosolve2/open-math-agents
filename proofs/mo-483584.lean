import OMAStatements.S_mo_483584

/-!
Exact Gaussian-prime orchard thresholds, from finite prime certificates,
integer-distance obstruction rays, and explicit rational slope covers.
Credit: Joseph O'Rourke (MO483584) and the merged statement's critical formula.
-/
noncomputable section
namespace Orchard483584

open OMA.S_mo_483584

lemma gap0_certificate : ∀ a b : Fin 3,tree a b → (a:ℕ)^2+(b:ℕ)^2<9 → 1≤(b:ℕ) := by unfold tree;decide
lemma gap5_certificate : ∀ a b : Fin 5,tree a b → (a:ℕ)^2+(b:ℕ)^2<17 →
    9≤((a:ℤ)-5*(b:ℤ))^2 := by unfold tree;decide
lemma gap7_certificate : ∀ a b : Fin 7,tree a b → (a:ℕ)^2+(b:ℕ)^2<37 →
    9≤((a:ℤ)-7*(b:ℤ))^2 := by unfold tree;decide
set_option maxRecDepth 4096 in
lemma gap9_certificate : ∀ a b : Fin 11,tree a b → (a:ℕ)^2+(b:ℕ)^2<101 →
    9≤((a:ℤ)-9*(b:ℤ))^2 := by unfold tree;decide

lemma gap0 {a b : ℕ} (ht : tree a b) (hs : a^2+b^2<9) : 1≤b := by
  have ha : a<3 := by nlinarith
  have hb : b<3 := by nlinarith
  exact gap0_certificate ⟨a,ha⟩ ⟨b,hb⟩ ht hs
lemma gap5 {a b : ℕ} (ht : tree a b) (hs : a^2+b^2<17) :
    (9:ℝ)≤((a:ℝ)-5*b)^2 := by
  have ha : a<5 := by nlinarith
  have hb : b<5 := by nlinarith
  exact_mod_cast gap5_certificate ⟨a,ha⟩ ⟨b,hb⟩ ht hs
lemma gap7 {a b : ℕ} (ht : tree a b) (hs : a^2+b^2<37) :
    (9:ℝ)≤((a:ℝ)-7*b)^2 := by
  have ha : a<7 := by nlinarith
  have hb : b<7 := by nlinarith
  exact_mod_cast gap7_certificate ⟨a,ha⟩ ⟨b,hb⟩ ht hs
lemma gap9 {a b : ℕ} (ht : tree a b) (hs : a^2+b^2<101) :
    (9:ℝ)≤((a:ℝ)-9*b)^2 := by
  have ha : a<11 := by nlinarith
  have hb : b<11 := by nlinarith
  exact_mod_cast gap9_certificate ⟨a,ha⟩ ⟨b,hb⟩ ht hs

lemma gap3 {a b : ℕ} (ht : tree a b) : (1:ℝ)≤((a:ℝ)-3*b)^2 := by
  have hne : a≠3*b := by
    intro h
    rcases ht.2 with hp|⟨hb,hp,hmod⟩
    · rw [h] at hp
      have hd2 : 2 ∣ (3*b)^2+b^2 := ⟨5*b^2,by ring⟩
      have hd5 : 5 ∣ (3*b)^2+b^2 := ⟨2*b^2,by ring⟩
      rcases (Nat.dvd_prime hp).mp hd2 with h2|h2
      · norm_num at h2
      rcases (Nat.dvd_prime hp).mp hd5 with h5|h5
      · norm_num at h5
      omega
    · have ha0 : a=0 := by simpa [hb] using h
      exact hp.ne_zero ha0
  have hn : (a:ℤ)-3*(b:ℤ)≠0 := by
    intro hz
    have heq : (a:ℤ)=3*(b:ℤ) := sub_eq_zero.mp hz
    apply hne
    exact_mod_cast heq
  have hi : (1:ℤ)≤((a:ℤ)-3*(b:ℤ))^2 := by
    rcases lt_or_gt_of_ne hn with h|h <;> nlinarith
  exact_mod_cast hi

lemma norm_min {a b : ℕ} (ht : tree a b) : 2≤a^2+b^2 := by
  rcases ht.2 with hp|⟨hb,hp,hmod⟩
  · exact hp.two_le
  · nlinarith [hp.two_le]


def Covers (N : ℕ) (c : ℝ) : Prop := ∀ t : ℝ,0≤t → t≤1 → ∃ a b : ℕ,
  tree a b ∧ a^2+b^2≤N ∧ ((a:ℝ)*t-b)^2≤c*(1+t^2)

lemma promote {N M : ℕ} {c d t : ℝ} (hN : N≤M) (hc : c≤d)
    (h : ∃ a b : ℕ,tree a b ∧ a^2+b^2≤N ∧ ((a:ℝ)*t-b)^2≤c*(1+t^2)) :
    ∃ a b : ℕ,tree a b ∧ a^2+b^2≤M ∧ ((a:ℝ)*t-b)^2≤d*(1+t^2) := by
  obtain ⟨a,b,ht,hs,hd⟩ := h
  exact ⟨a,b,ht,hs.trans hN,hd.trans (mul_le_mul_of_nonneg_right hc (by positivity))⟩

lemma tail2 (t : ℝ) (ht : 1/3≤t) (h1 : t≤1) :
    ∃ a b : ℕ,tree a b ∧ a^2+b^2≤5 ∧ ((a:ℝ)*t-b)^2≤(1/10:ℝ)*(1+t^2) := by
  by_cases h : t≤2/3
  · refine ⟨2,1,by norm_num[tree],by norm_num,?_⟩
    norm_num
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht)
      (show t-9/13≤0 by linarith)]
  · refine ⟨1,1,by norm_num[tree],by norm_num,?_⟩
    norm_num
    have hsq : t^2≤t := by nlinarith [mul_nonneg (show 0≤t by linarith) (sub_nonneg.mpr h1)]
    nlinarith

lemma tail4 (t : ℝ) (ht : 1/5≤t) (h1 : t≤1) :
    ∃ a b : ℕ,tree a b ∧ a^2+b^2≤17 ∧ ((a:ℝ)*t-b)^2≤(1/10:ℝ)*(1+t^2) := by
  by_cases h : t≤1/3
  · refine ⟨4,1,by norm_num[tree],by norm_num,?_⟩
    norm_num
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0≤t-9/53 by linarith) (sub_nonpos.mpr h)]
  · exact promote (by norm_num) le_rfl (tail2 t (by linarith) h1)

lemma covers2 : Covers 2 1 := by
  intro t ht h1
  refine ⟨1,1,by norm_num[tree],by norm_num,?_⟩
  norm_num
  nlinarith

lemma covers9 : Covers 9 (9/26) := by
  intro t ht h1
  by_cases h : t≤1/5
  · refine ⟨3,0,by norm_num[tree],by norm_num,?_⟩
    norm_num
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤1/5+t by linarith)]
  · by_cases h' : t≤1/2
    · refine ⟨2,1,by norm_num[tree],by norm_num,?_⟩
      norm_num
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0≤t-1/5 by linarith)
        (show t-17/19≤0 by linarith)]
    · refine ⟨1,1,by norm_num[tree],by norm_num,?_⟩
      norm_num
      have hsq : t^2≤t := by nlinarith [mul_nonneg ht (sub_nonneg.mpr h1)]
      nlinarith

lemma covers17 : Covers 17 (9/50) := by
  intro t ht h1
  by_cases h : t≤1/7
  · refine ⟨3,0,by norm_num[tree],by norm_num,?_⟩
    norm_num
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤1/7+t by linarith)]
  · by_cases h' : t≤1/3
    · refine ⟨4,1,by norm_num[tree],by norm_num,?_⟩
      norm_num
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0≤t-1/7 by linarith)
        (show t-41/113≤0 by linarith)]
    · exact promote (by norm_num) (by norm_num) (tail2 t (by linarith) h1)

lemma covers37 : Covers 37 (9/82) := by
  intro t ht h1
  by_cases h : t≤1/9
  · refine ⟨3,0,by norm_num[tree],by norm_num,?_⟩
    norm_num
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤1/9+t by linarith)]
  · by_cases h' : t≤1/5
    · refine ⟨6,1,by norm_num[tree],by norm_num,?_⟩
      norm_num
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0≤t-1/9 by linarith)
        (show t-73/327≤0 by linarith)]
    · exact promote (by norm_num) (by norm_num) (tail4 t (by linarith) h1)

lemma covers101 : Covers 101 (1/10) := by
  intro t ht h1
  by_cases h : t≤1/10
  · refine ⟨3,0,by norm_num[tree],by norm_num,?_⟩
    norm_num
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤1/10+t by linarith)]
  · by_cases h' : t≤1/8
    · refine ⟨10,1,by norm_num[tree],by norm_num,?_⟩
      norm_num
      have hsq : t^2≤(1/10+1/8)*t-(1/10:ℝ)*(1/8) := by
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0≤t-1/10 by linarith) (sub_nonpos.mpr h')]
      nlinarith
    · by_cases h'' : t≤1/5
      · refine ⟨6,1,by norm_num[tree],by norm_num,?_⟩
        norm_num
        have hsq : t^2≤(1/8+1/5)*t-(1/8:ℝ)*(1/5) := by
          nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0≤t-1/8 by linarith) (sub_nonpos.mpr h'')]
        nlinarith
      · exact promote (by norm_num) le_rfl (tail4 t (by linarith) h1)


lemma necessary_radius {R r : ℝ} (h : blocked R r) : 2≤R^2 := by
  obtain ⟨a,b,ht,hs,hd⟩ := h 0 (by norm_num) (by norm_num)
  have hn : (2:ℝ)≤(a:ℝ)^2+(b:ℝ)^2 := by exact_mod_cast norm_min ht
  exact hn.trans hs

lemma necessary_critical {R r : ℝ} (h : blocked R r) : criticalSq (R^2)≤r^2 := by
  unfold criticalSq
  split_ifs with h9 h17 h37 h101
  · obtain ⟨a,b,ht,hs,hd⟩ := h 0 (by norm_num) (by norm_num)
    have hn : a^2+b^2<9 := by exact_mod_cast (lt_of_le_of_lt hs h9)
    have hb : (1:ℝ)≤b := by exact_mod_cast gap0 ht hn
    norm_num at hd
    nlinarith
  · obtain ⟨a,b,ht,hs,hd⟩ := h (1/5) (by norm_num) (by norm_num)
    have hn : a^2+b^2<17 := by exact_mod_cast (lt_of_le_of_lt hs h17)
    have hg := gap5 ht hn
    nlinarith
  · obtain ⟨a,b,ht,hs,hd⟩ := h (1/7) (by norm_num) (by norm_num)
    have hn : a^2+b^2<37 := by exact_mod_cast (lt_of_le_of_lt hs h37)
    have hg := gap7 ht hn
    nlinarith
  · obtain ⟨a,b,ht,hs,hd⟩ := h (1/9) (by norm_num) (by norm_num)
    have hn : a^2+b^2<101 := by exact_mod_cast (lt_of_le_of_lt hs h101)
    have hg := gap9 ht hn
    nlinarith
  · obtain ⟨a,b,ht,hs,hd⟩ := h (1/3) (by norm_num) (by norm_num)
    have hg := gap3 ht
    nlinarith

lemma blocked_of_cover {N : ℕ} {c R r : ℝ} (hcover : Covers N c)
    (hs : (N:ℝ)≤R^2) (hc : c≤r^2) : blocked R r := by
  intro t ht h1
  obtain ⟨a,b,htree,hn,hd⟩ := hcover t ht h1
  have hnr : (a:ℝ)^2+(b:ℝ)^2≤(N:ℝ) := by exact_mod_cast hn
  exact ⟨a,b,htree,hnr.trans hs,hd.trans (mul_le_mul_of_nonneg_right hc (by positivity))⟩

lemma sufficient {R r : ℝ} (hR : 2≤R^2) (hr : criticalSq (R^2)≤r^2) : blocked R r := by
  unfold criticalSq at hr
  split_ifs at hr with h9 h17 h37 h101
  · exact blocked_of_cover covers2 (by norm_num;exact hR) hr
  · exact blocked_of_cover covers9 (by norm_num;linarith) hr
  · exact blocked_of_cover covers17 (by norm_num;linarith) hr
  · exact blocked_of_cover covers37 (by norm_num;linarith) hr
  · exact blocked_of_cover covers101 (by norm_num;linarith) hr

lemma root (R r : ℝ) (hR : 0≤R) (hr : 0≤r) :
    blocked R r ↔ 2≤R^2 ∧ criticalSq (R^2)≤r^2 := by
  exact ⟨fun h => ⟨necessary_radius h,necessary_critical h⟩,fun h => sufficient h.1 h.2⟩

end Orchard483584

theorem OMA.solution : type_of% @OMA.S_mo_483584.main := Orchard483584.root
