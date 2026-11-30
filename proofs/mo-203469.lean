import OMAStatements.S_mo_203469

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_203469.main := by
  intro C inst A B D f g ef mf eg hg efg mfg
  classical
  by_contra! hall
  apply hg
  constructor
  intro T k l hkl
  obtain ⟨P,e,a,he,ha⟩ := hall T k
  obtain ⟨Q,d,b,hd,hb⟩ := hall P (e ≫ l)
  letI := he
  letI := hd
  apply (cancel_epi e).mp
  apply (cancel_epi d).mp
  have h₁ : (d ≫ a) ≫ f = d ≫ e ≫ k := by simp [Category.assoc, ← ha]
  have h₂ : (d ≫ a) ≫ f ≫ g = b ≫ f ≫ g := by
    calc
      _ = (d ≫ e ≫ k) ≫ g := by rw [← h₁]; simp
      _ = (d ≫ e ≫ l) ≫ g := by simp [Category.assoc,hkl]
      _ = b ≫ f ≫ g := by rw [hb]; simp
  have h₃ : d ≫ a = b := (cancel_mono (f ≫ g)).mp h₂
  rw [← h₁,h₃,← hb]
