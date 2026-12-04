import OMAStatements.S_mo_259513

open OMA.S_mo_259513 Finset
namespace OMA.X_mo_259513

private theorem consAccept {n} (r : Row (n+1)) (x : Fin n → ℚ) (z : ℚ) :
    accepts r (Fin.cons z x) ↔ r.coeff 0*z + leftSide r x ≤ r.rhs := by
  simp [accepts,Fin.sum_univ_succ,leftSide]

private theorem pairedAccept {n} (l u : Row (n+1)) (x : Fin n → ℚ) :
    accepts (paired l u) x ↔ bound l x ≤ bound u x := by
  have term (r : Row (n+1)) :
      (∑ i, r.coeff i.succ / r.coeff 0 * x i) = leftSide r x / r.coeff 0 := by
    unfold leftSide
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold accepts paired
  dsimp only
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib,term,term]
  simp only [bound,sub_div]
  constructor <;> intro h <;> linarith

private theorem lo {n} {r : Row (n+1)} {x : Fin n → ℚ} {z : ℚ} (h : r.coeff 0 < 0) :
    accepts r (Fin.cons z x) ↔ bound r x ≤ z := by
  rw [consAccept,bound,div_le_iff_of_neg h]
  constructor <;> intro h' <;> linarith [mul_comm z (r.coeff 0)]

private theorem up {n} {r : Row (n+1)} {x : Fin n → ℚ} {z : ℚ} (h : 0 < r.coeff 0) :
    accepts r (Fin.cons z x) ↔ z ≤ bound r x := by
  rw [consAccept,bound,le_div_iff₀ h]
  constructor <;> intro h' <;> linarith [mul_comm z (r.coeff 0)]

private theorem proj {n} (S : Finset (Row (n+1))) (x : Fin n → ℚ) :
    feasible (projection S) x ↔ ∃ z : ℚ, feasible S (Fin.cons z x) := by
  classical
  have pairMem {l u} (hl : l ∈ lowers S) (hu : u ∈ uppers S) : paired l u ∈ projection S :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(l,u),Finset.mem_product.mpr ⟨hl,hu⟩,rfl⟩)
  constructor
  · intro h
    have hh (l) (hl : l ∈ lowers S) (u) (hu : u ∈ uppers S) :
        bound l x ≤ bound u x := (pairedAccept ..).mp (h _ (pairMem hl hu))
    have between : ∃ z : ℚ, (∀ l ∈ lowers S, bound l x ≤ z) ∧ (∀ u ∈ uppers S, z ≤ bound u x) := by
      by_cases hl : (lowers S).Nonempty
      · exact ⟨(lowers S).sup' hl (fun l => bound l x),fun l hm => Finset.le_sup' (fun l => bound l x) hm,
          fun u hu => (Finset.sup'_le_iff ..).mpr (fun l hm => hh l hm u hu)⟩
      · by_cases hu : (uppers S).Nonempty
        · exact ⟨(uppers S).inf' hu (fun u => bound u x),fun l hm => (hl ⟨l,hm⟩).elim,
            fun u hm => Finset.inf'_le (fun u => bound u x) hm⟩
        · exact ⟨0,fun l hm => (hl ⟨l,hm⟩).elim,fun u hm => (hu ⟨u,hm⟩).elim⟩
    obtain ⟨z,hl,hu⟩ := between
    refine ⟨z,fun r hr => ?_⟩
    rcases lt_trichotomy (r.coeff 0) 0 with hneg | heq | hpos
    · exact (lo hneg).mpr (hl r (Finset.mem_filter.mpr ⟨hr,hneg⟩))
    · have hmem : tailRow r ∈ projection S := Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨r,Finset.mem_filter.mpr ⟨hr,heq⟩,rfl⟩)
      rw [consAccept,heq,zero_mul,zero_add]
      exact h _ hmem
    · exact (up hpos).mpr (hu r (Finset.mem_filter.mpr ⟨hr,hpos⟩))
  · rintro ⟨z,h⟩ r hr
    rcases Finset.mem_union.mp hr with hr | hr
    · obtain ⟨r,hrf,rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨hrS,he⟩ := Finset.mem_filter.mp hrf
      have hr0 := (consAccept ..).mp (h r hrS)
      change leftSide r x ≤ r.rhs
      simpa only [he,zero_mul,zero_add] using hr0
    · obtain ⟨⟨l,u⟩,hm,rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨hl,hu⟩ := Finset.mem_product.mp hm
      obtain ⟨hl,hn⟩ := Finset.mem_filter.mp hl
      obtain ⟨hu,hp⟩ := Finset.mem_filter.mp hu
      exact (pairedAccept ..).mpr (((lo hn).mp (h l hl)).trans ((up hp).mp (h u hu)))

theorem rational (n) (S : Finset (Row n)) : hasRational n S = true ↔ ∃ p, feasible S p := by
  induction n with
  | zero =>
    rw [hasRational,decide_eq_true_eq]
    constructor
    · exact fun h => ⟨_,h⟩
    · rintro ⟨p,h⟩
      rwa [Subsingleton.elim p (fun _ => 0)] at h
  | succ n ih =>
    rw [hasRational,ih]
    constructor
    · rintro ⟨x,h⟩
      obtain ⟨z,hz⟩ := (proj S x).mp h
      exact ⟨_,hz⟩
    · rintro ⟨p,hp⟩
      exact ⟨Fin.tail p,(proj S _).mpr ⟨p 0,by simpa only [Fin.cons_self_tail] using hp⟩⟩

private theorem out {n} (i : Fin n) (R : ℕ) (s : ℚ) (p : Fin n → ℚ) :
    accepts (outside i R s) p ↔ s*p i ≤ -((R:ℚ)+1) := by
  classical
  simp [accepts,outside,Pi.single_apply,ite_mul]

theorem fit {n} (S : Finset (Row n)) (R : ℕ) : fits S R = true ↔
    ∀ x, feasible S x → ∀ i, -((R:ℚ)+1) < x i ∧ x i < (R:ℚ)+1 := by
  classical
  have bf (b : Bool) : b = false ↔ ¬ b = true := by cases b <;> decide
  simp only [fits,decide_eq_true_eq,bf,rational,not_exists]
  constructor
  · intro h x hx i
    specialize h i
    constructor
    · by_contra! hw
      apply h.1 x
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact (out ..).mpr (by simpa using hw)
      · exact hx r hr
    · by_contra! hw
      apply h.2 x
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact (out ..).mpr (by linarith)
      · exact hx r hr
  · intro h i
    constructor <;> intro x hx
    · have hh := h x (fun r hr => hx r (Finset.mem_insert_of_mem hr)) i
      have ho := (out ..).mp (hx _ (Finset.mem_insert_self ..))
      linarith
    · have hh := h x (fun r hr => hx r (Finset.mem_insert_of_mem hr)) i
      have ho := (out ..).mp (hx _ (Finset.mem_insert_self ..))
      linarith

end OMA.X_mo_259513
open OMA.X_mo_259513
theorem OMA.solution : type_of% @OMA.S_mo_259513.main := by
  classical
  intro n S h
  obtain ⟨R₀,h₀⟩ := h
  constructor
  · have ht : fits S R₀ = true := (fit ..).mpr (by
      intro p hp i
      obtain ⟨hl,hu⟩ := h₀ p hp i
      constructor <;> linarith)
    exact ⟨R₀,decide (smallGraph S R₀).Preconnected,by simp [trial,ht]⟩
  · intro R b h
    by_cases hf : fits S R = true
    · have hbox (v : {p // isSite S p}) : v.val ∈ box R := by
        apply Fintype.mem_piFinset.mpr
        intro i
        obtain ⟨hl,hu⟩ := (fit ..).mp hf (fun j => (v.val j : ℚ)) v.property i
        have hl' : -((R:ℤ)+1) < v.val i := by exact_mod_cast hl
        have hu' : v.val i < (R:ℤ)+1 := by exact_mod_cast hu
        refine Finset.mem_image.mpr ⟨(v.val i+R).toNat,Finset.mem_range.mpr ?_,?_⟩ <;> omega
      let e : Small S R ≃ {p // isSite S p} :=
        ⟨includeSmall S R,fun v => ⟨v.val,hbox v,v.property⟩,fun _ => rfl,fun _ => rfl⟩
      have he : (smallGraph S R).Preconnected ↔ (graph S).Preconnected :=
        (SimpleGraph.Iso.comap e (graph S)).preconnected_iff
      simp only [trial,hf,if_true,Option.some.injEq] at h
      subst b
      rw [decide_eq_true_eq]
      exact he
    · simp [trial,hf] at h
