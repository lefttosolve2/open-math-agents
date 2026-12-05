import OMAStatements.S_mo_140398
import Mathlib
open OMA.S_mo_140398
private def cv (v : V) : V := fun j => star (v j)
private def ca {d} (a : Coeff d) : Coeff d := fun i => cv (a i)
@[simp] private theorem cv_cv (v : V) : cv (cv v) = v := by ext j; simp [cv]
@[simp] private theorem cv0 : cv 0 = 0 := by ext j; simp [cv]
@[simp] private theorem cv_s (s : ℂ) (v : V) : cv (s • v) = star s • cv v := by ext j; simp [cv, Pi.smul_apply, smul_eq_mul]
@[simp] private theorem vca {d} (a : Coeff d) (t : ℂ) : val (ca a) t = cv (val a (star t)) := by ext j; simp [val, ca, cv, mul_comm]
private theorem gca {d} {a : Coeff d} (h : good a) : good (ca a) := by
  classical
  obtain ⟨h1,h2,E,h3⟩ := h
  refine ⟨fun e => h1 ?_, fun t e => h2 (star t) ?_, E.image star, ?_⟩
  · simpa [topv, ca] using congrArg cv e
  · simpa using congrArg cv e
  · intro t ht u s e
    have hh : star t ∉ E := fun he => ht (Finset.mem_image.mpr ⟨star t, he, star_star t⟩)
    have he := h3 (star t) hh (star u) (star s) (by simpa using congrArg cv e)
    simpa using congrArg star he
private theorem cca {d} (a : Coeff d) : conjC (cone a) = cone (ca a) := by
  ext v
  change ((∃ t s, cv v = s • val a t) ∨ ∃ s, cv v = s • topv a) ↔ _
  constructor
  · rintro (⟨t,s,h⟩|⟨s,h⟩)
    · exact Or.inl ⟨star t, star s, by simpa using congrArg cv h⟩
    · exact Or.inr ⟨star s, by simpa [ca,topv] using congrArg cv h⟩
  · rintro (⟨t,s,h⟩|⟨s,h⟩)
    · exact Or.inl ⟨star t, star s, by simpa using congrArg cv h⟩
    · exact Or.inr ⟨star s, by simpa [ca,topv] using congrArg cv h⟩
theorem OMA.solution : type_of% @OMA.S_mo_140398.main := by
  classical
  intro d N hd p hp S hS hN
  have inv : Function.Involutive conjC := by intro C; ext v; simp [conjC]
  have closed : ∀ C ∈ S, conjC C ∈ S := by
    intro C h
    change C ∈ (↑S : Set _) at h
    rw [hS] at h
    change conjC C ∈ (↑S : Set _)
    rw [hS]
    obtain ⟨⟨a,ha,rfl⟩,hh⟩ := h
    exact ⟨⟨ca a,gca ha,cca a⟩, fun i => by simpa [conjC] using hh i⟩
  subst N
  clear hS
  revert closed
  refine Finset.strongInductionOn S ?_
  intro S ih closed
  by_cases he : S.Nonempty
  · obtain ⟨x,hx⟩ := he
    by_cases hf : conjC x = x
    · have h := ih (S.erase x) (Finset.erase_ssubset hx) (by intro y hy; simp only [Finset.mem_erase] at hy ⊢; exact ⟨fun e => hy.1 (inv.injective (e.trans hf.symm)), closed y hy.2⟩)
      have h1 := Finset.card_erase_add_one hx
      have eq : S.filter (fun C => conjC C = C) = insert x ((S.erase x).filter (fun C => conjC C = C)) := by
        conv_lhs => rw [← Finset.insert_erase hx]
        rw [Finset.filter_insert, if_pos hf]
      rw [eq, Finset.card_insert_of_notMem (by simp)]
      omega
    · let y := conjC x
      have hy : y ∈ S := closed x hx
      have hy' : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hf,hy⟩
      have h := ih ((S.erase x).erase y) ((Finset.erase_ssubset hy').trans (Finset.erase_ssubset hx)) (by
        intro z hz
        simp only [Finset.mem_erase] at hz ⊢
        exact ⟨fun e => hz.2.1 (inv.injective e),fun e => hz.1 (by simpa [y,inv z] using congrArg conjC e),closed z hz.2.2⟩)
      have hh : conjC y ≠ y := by change conjC (conjC x) ≠ conjC x; rw [inv]; exact Ne.symm hf
      have eq : (((S.erase x).erase y).filter (fun C => conjC C = C)) = S.filter (fun C => conjC C = C) := by ext z; simp only [Finset.mem_filter,Finset.mem_erase]; aesop
      rw [eq] at h
      have h1 := Finset.card_erase_add_one hx
      have h2 := Finset.card_erase_add_one hy'
      omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]
