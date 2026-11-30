import OMAStatements.S_mo_212865

-- Credit: ＠zanperko (Žan Perko), shorter proof

theorem OMA.solution : type_of% @OMA.S_mo_212865.main := by
  intro n _ _
  generalize h:n=k
  obtain ⟨a,g⟩:∃a,a=k/5+1:=⟨_,rfl⟩
  interval_cases n<;>first|(refine⟨k,k,k,k/2,?_⟩;norm_num[←h];done)|(refine⟨k/3,k,2*k,2*k,?_⟩;norm_num[←h];done)|(refine⟨(k+1)/3,k*(k+1)/3,(k+1)/2,k*(k+1)/2,?_⟩;norm_num[←h];done)|(refine⟨k/5*4,k/5*4,k/5*4,k/5*4,?_⟩;norm_num[←h];done)|(refine⟨2*a,2*a,2*k*a,2*k*a,?_⟩;norm_num[g,←h];done)|(refine⟨a,k*a,2*k*a,2*k*a,?_⟩;norm_num[g,←h];done)|(refine⟨a,k*a,k*a,k*a,?_⟩;norm_num[g,←h];done)|(refine⟨8,56,62,434,?_⟩;norm_num[←h];done)|(refine⟨16,61,488,976,?_⟩;norm_num[←h];done)|(refine⟨52,77,88,88,?_⟩;norm_num[←h])
