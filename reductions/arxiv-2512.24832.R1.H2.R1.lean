import OMAReductions.R_arxiv_2512_24832_R1

open OMA.S_arxiv_2512_24832
namespace OMA.R_arxiv_2512_24832_R1_H2_R1

private theorem distance_parameter_pos {d : ℝ} (hd : 0 < d) :
    0 < Real.sqrt ((Real.cosh d - 1) / 2) := by
  have hc := Real.one_lt_cosh.mpr hd.ne'
  exact Real.sqrt_pos.2 (by linarith)

/-- A vertical chord at horizontal coordinate x attains every positive
edge ratio below the sharp supremum for the given distance. -/
private theorem edge_ratio_witness {d t : ℝ} (hd : 0 < d) (ht : 0 < t)
    (hsmall : t < Real.sqrt ((Real.cosh d - 1) / 2)) :
    ∃ p q : Disk, hyperbolicDistance p q = d ∧
      (p.val.1*q.val.2-p.val.2*q.val.1) /
        (1-p.val.1*q.val.1-p.val.2*q.val.2) = t := by
  let s := Real.sqrt ((Real.cosh d - 1) / 2)
  have hs : 0 < s := distance_parameter_pos hd
  have hsC : s^2 = (Real.cosh d - 1) / 2 :=
    Real.sq_sqrt (by linarith [Real.one_le_cosh d])
  have hts : t < s := hsmall
  let δ := (s^2-t^2)/(s^2*(1+t^2))
  have hden : 0 < s^2*(1+t^2) := by positivity
  have hδ : 0 < δ := by
    exact div_pos (by nlinarith [mul_pos (sub_pos.mpr hts) (add_pos hs ht)]) hden
  have hδlt : δ < 1 := by
    apply (div_lt_one hden).2
    nlinarith [sq_pos_of_pos ht, mul_nonneg (sq_nonneg s) (sq_nonneg t)]
  have hδeq : δ*(s^2*(1+t^2)) = s^2-t^2 :=
    div_mul_cancel₀ _ hden.ne'
  let x := Real.sqrt (1-δ)
  let y := Real.sqrt (s^2*δ^2/(1+s^2*δ))
  have hx : x^2 = 1-δ := Real.sq_sqrt (by linarith)
  have hpos : 0 < 1+s^2*δ := by positivity
  have hy : y^2 = s^2*δ^2/(1+s^2*δ) := Real.sq_sqrt (by positivity)
  have hyeq : y^2*(1+s^2*δ) = s^2*δ^2 := by
    rw [hy]
    exact div_mul_cancel₀ _ hpos.ne'
  have hδy : 0 < δ-y^2 := by
    have he : (δ-y^2)*(1+s^2*δ) = δ := by linear_combination -hyeq
    apply (mul_pos_iff_of_pos_right hpos).mp
    rwa [he]
  let p : Disk := ⟨(x,0), by change x^2+0^2 < 1; linarith⟩
  let q : Disk := ⟨(x,y), by change x^2+y^2 < 1; linarith⟩
  have hxδ : 1-x^2 = δ := by linarith
  have hdist : hyperbolicDistance p q = d := by
    have hfrac : y^2/(δ*(δ-y^2)) = s^2 := by
      apply (div_eq_iff (mul_pos hδ hδy).ne').2
      linear_combination hyeq
    change Real.arcosh (1+2*((x-x)^2+(0-y)^2)/
      ((1-x^2-0^2)*(1-x^2-y^2))) = d
    simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_sub, neg_sq,
      zero_add, sub_zero]
    rw [hxδ, mul_div_assoc, hfrac, show 1+2*s^2 = Real.cosh d by linarith]
    exact Real.arcosh_cosh hd.le
  have hratio_sq : (x*y/δ)^2 = t^2 := by
    calc
      (x*y/δ)^2 = x^2*(y^2*(1+s^2*δ))/(δ^2*(1+s^2*δ)) := by
        field_simp [hδ.ne', hpos.ne']
      _ = t^2 := by
        rw [hx,hyeq]
        apply (div_eq_iff (mul_pos (sq_pos_of_pos hδ) hpos).ne').2
        linear_combination -δ^2*hδeq
  have hratio_nonneg : 0 ≤ x*y/δ := by
    exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hδ.le
  have hratio : x*y/δ = t := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hratio_sq with he | he
    · exact he
    · linarith
  refine ⟨p,q,hdist,?_⟩
  change (x*y-0*x)/(1-x*x-0*y) = t
  simpa [← pow_two, hxδ] using hratio

/-- A single contact edge supplies a prescribed signed-area contribution
up to any strict threshold below the supremum. -/
private theorem edge_witness {d a : ℝ} (hd : 0 < d)
    (ha : a < 2*Real.arctan (Real.sqrt ((Real.cosh d-1)/2))) :
    ∃ p q : Disk, hyperbolicDistance p q = d ∧
      a ≤ 2*Real.arctan (((p.val.1*q.val.2-p.val.2*q.val.1) /
        (1-p.val.1*q.val.1-p.val.2*q.val.2))) := by
  let s := Real.sqrt ((Real.cosh d-1)/2)
  have hs : 0 < Real.arctan s := Real.arctan_pos.mpr (distance_parameter_pos hd)
  have hmax : max 0 (a/2) < Real.arctan s := max_lt hs (by linarith)
  let θ := (max 0 (a/2) + Real.arctan s) / 2
  have hθ : 0 < θ := by dsimp [θ]; linarith [le_max_left (0 : ℝ) (a/2)]
  have hθs : θ < Real.arctan s := by dsimp [θ]; linarith
  have haθ : a ≤ 2*θ := by dsimp [θ]; linarith [le_max_right (0 : ℝ) (a/2)]
  have he : Real.arctan (Real.tan θ) = θ :=
    Real.arctan_tan (by linarith [Real.pi_pos]) (hθs.trans (Real.arctan_lt_pi_div_two s))
  have ht : 0 < Real.tan θ := Real.arctan_pos.mp (by rwa [he])
  have hts : Real.tan θ < s := Real.arctan_lt_arctan_iff.mp (by rwa [he])
  obtain ⟨p,q,hdist,hratio⟩ := edge_ratio_witness hd ht hts
  exact ⟨p,q,hdist,by rw [hratio, he]; exact haθ⟩

/-- Replace the first certificate by its explicit rounded contact bound. -/
def H1 : Prop :=
  ∀ d : ℝ, 13/20 ≤ d → d ≤ 2/3 → ∀ n : ℕ, 0 < n →
    maxContacts d n ≤ n ∨
    3 * maxContacts d n + 2 * (68 * (n - 1) / 159 + 1) + 9 ≤ 8 * n

/-- Replace the second certificate by a density bound and a finite correction. -/
def H2 : Prop :=
  ∀ d : ℝ, 547858/1000000 ≤ d → d ≤ 13/20 → ∀ n : ℕ, 0 < n →
    maxContacts d n ≤ n ∨
      (maxContacts d n : ℝ) ≤ (238196599/100000000 : ℝ) * n ∧
      3 * maxContacts d n + 9 ≤ 8 * n

theorem main : H1 → H2 → OMA.R_arxiv_2512_24832_R1.H2 := by
  intro hfirst hsecond
  constructor
  · intro d hlo hhi n hn
    rcases hfirst d hlo hhi n hn with h | h
    · exact Or.inl h
    right
    let b := 68*(n-1)/159+1
    have hn2 : 2 ≤ n := by omega
    have hdiv := Nat.div_mul_le_self (68*(n-1)) 159
    have hb : b ≤ 2*n-2 := by dsimp [b]; omega
    have hlt : 68*(n-1) < 159*b := by
      dsimp [b]
      have hmod := Nat.mod_add_div (68*(n-1)) 159
      have hrem := Nat.mod_lt (68*(n-1)) (by decide : 0 < 159)
      omega
    have hbR : (b:ℝ) + 2 ≤ 2*(n:ℝ) := by
      exact_mod_cast (by omega : b + 2 ≤ 2*n)
    have hltR : 68*((n-1:ℕ):ℝ) < 159*(b:ℝ) := by exact_mod_cast hlt
    rw [Nat.cast_sub hn, Nat.cast_one] at hltR
    have hd : 0 < d := by linarith
    let L := 2*Real.arctan (Real.sqrt ((Real.cosh d-1)/2))
    have hL : 0 < L := mul_pos (by norm_num) (Real.arctan_pos.mpr (distance_parameter_pos hd))
    let A := (34/125:ℝ)*L
    let D := 2*(n:ℝ)-2-b
    have hD : 0 ≤ D := by dsimp [D]; linarith
    have hDb : (34/125:ℝ)*D < b := by dsimp [D]; linarith
    have hAd : A*D < L*b := by
      calc
        A*D = L*((34/125:ℝ)*D) := by dsimp [A]; ring
        _ < L*b := mul_lt_mul_of_pos_left hDb hL
    have hbpos : (0:ℝ) < b := by exact_mod_cast (by dsimp [b]; omega : 0 < b)
    have hquot : A*D/(b:ℝ) < L := (div_lt_iff₀ hbpos).2 hAd
    obtain ⟨p,q,hdist,ha⟩ := edge_witness hd hquot
    refine ⟨b, fun _ => p, fun _ => q, A, fun _ => hdist, hL, ?_, hD, ?_, ?_⟩
    · dsimp [A]; linarith
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_comm (b:ℝ)]
      exact (div_le_iff₀ hbpos).1 ha
    · exact_mod_cast h
  · intro d hlo hhi
    refine ⟨3,1,1,3-(238196599/100000000:ℝ),3,0,1,Or.inl rfl,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    intro n hn
    rcases hsecond d hlo hhi n hn with h | ⟨hc,he⟩
    · exact Or.inl h
    right
    let F := 3*n-3-maxContacts d n
    have hF : F + maxContacts d n + 3 = 3*n := by dsimp [F]; omega
    have hFR : (F:ℝ) + (maxContacts d n:ℝ) + 3 = 3*n := by exact_mod_cast hF
    have hnF : n ≤ 3*F := by omega
    refine ⟨0,F,?_,?_,?_⟩
    · exact_mod_cast (by simpa using hnF : n ≤ 0+3*F)
    · push_cast
      linarith
    · push_cast
      linarith

end OMA.R_arxiv_2512_24832_R1_H2_R1
