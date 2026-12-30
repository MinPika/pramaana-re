import PrameyaRE.V2.Ex2

namespace Agree.Ex2

theorem fwd_R_11_7g : type_of% @V2.Ex2.R_11_7g := by
  first
  | exact @Ex2.R_11_7g
  | (intros; have h := @Ex2.R_11_7g; grind)
  | (intros; have h := @Ex2.R_11_7g; simp only [Ex2.meetsC030] at *; grind)
  | (intros; have h := @Ex2.R_11_7g; simp_all [Ex2.meetsC030])
  | (intros; have h := @Ex2.R_11_7g; simp [Ex2.meetsC030] at *; grind)
  | (intros; have h := @Ex2.R_11_7g; rename_i x; cases x <;> simp_all [Ex2.meetsC030])
  | (intros; have h := @Ex2.R_11_7g; rename_i x _; cases x <;> simp_all [Ex2.meetsC030])
  | (intros; have h := @Ex2.R_11_7g; (repeat' constructor) <;> simp_all [Ex2.meetsC030])
  | (intros; have h := @Ex2.R_11_7g; (repeat' constructor) <;> grind)

theorem bwd_R_11_7g : type_of% @Ex2.R_11_7g := by
  first
  | exact @V2.Ex2.R_11_7g
  | (intros; have h := @V2.Ex2.R_11_7g; grind)
  | (intros; have h := @V2.Ex2.R_11_7g; simp only [Ex2.meetsC030] at *; grind)
  | (intros; have h := @V2.Ex2.R_11_7g; simp_all [Ex2.meetsC030])
  | (intros; have h := @V2.Ex2.R_11_7g; simp [Ex2.meetsC030] at *; grind)
  | (intros; have h := @V2.Ex2.R_11_7g; rename_i x; cases x <;> simp_all [Ex2.meetsC030])
  | (intros; have h := @V2.Ex2.R_11_7g; rename_i x _; cases x <;> simp_all [Ex2.meetsC030])
  | (intros; have h := @V2.Ex2.R_11_7g; (repeat' constructor) <;> simp_all [Ex2.meetsC030])
  | (intros; have h := @V2.Ex2.R_11_7g; (repeat' constructor) <;> grind)

theorem fwd_R_11_7h : type_of% @V2.Ex2.R_11_7h := by
  first
  | exact @Ex2.R_11_7h
  | (intros; have h := @Ex2.R_11_7h; grind)
  | (intros; have h := @Ex2.R_11_7h; simp only [Ex2.meetsC030] at *; grind)
  | (intros; have h := @Ex2.R_11_7h; simp_all [Ex2.meetsC030])
  | (intros; have h := @Ex2.R_11_7h; simp [Ex2.meetsC030] at *; grind)
  | (intros; have h := @Ex2.R_11_7h; rename_i x; cases x <;> simp_all [Ex2.meetsC030])
  | (intros; have h := @Ex2.R_11_7h; rename_i x _; cases x <;> simp_all [Ex2.meetsC030])
  | (intros; have h := @Ex2.R_11_7h; (repeat' constructor) <;> simp_all [Ex2.meetsC030])
  | (intros; have h := @Ex2.R_11_7h; (repeat' constructor) <;> grind)

theorem bwd_R_11_7h : type_of% @Ex2.R_11_7h := by
  first
  | exact @V2.Ex2.R_11_7h
  | (intros; have h := @V2.Ex2.R_11_7h; grind)
  | (intros; have h := @V2.Ex2.R_11_7h; simp only [Ex2.meetsC030] at *; grind)
  | (intros; have h := @V2.Ex2.R_11_7h; simp_all [Ex2.meetsC030])
  | (intros; have h := @V2.Ex2.R_11_7h; simp [Ex2.meetsC030] at *; grind)
  | (intros; have h := @V2.Ex2.R_11_7h; rename_i x; cases x <;> simp_all [Ex2.meetsC030])
  | (intros; have h := @V2.Ex2.R_11_7h; rename_i x _; cases x <;> simp_all [Ex2.meetsC030])
  | (intros; have h := @V2.Ex2.R_11_7h; (repeat' constructor) <;> simp_all [Ex2.meetsC030])
  | (intros; have h := @V2.Ex2.R_11_7h; (repeat' constructor) <;> grind)

end Agree.Ex2
