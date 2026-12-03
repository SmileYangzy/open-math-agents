import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H2_R2

/-! Split the remaining colorings according to two more sites. -/

namespace OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ r : Fin 217 → Bool, r 126 = true → r 57 = false →
    r 137 = true → r 159 = true →
    r 108 = true → r (Fin.ofNat 217 123) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 123 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

def H2 : Prop :=
  ∀ r : Fin 217 → Bool, r 126 = true → r 57 = false →
    r 137 = true → r 159 = false →
    r 108 = true → r (Fin.ofNat 217 123) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 123 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

def H3 : Prop :=
  ∀ r : Fin 217 → Bool, r 126 = true → r 57 = false →
    r 137 = false → r 105 = true →
    r 108 = true → r (Fin.ofNat 217 123) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 123 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

def H4 : Prop :=
  ∀ r : Fin 217 → Bool, r 126 = true → r 57 = false →
    r 137 = false → r 105 = false →
    r 108 = true → r (Fin.ofNat 217 123) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 123 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H2_R2.H2 := by
  intro tt tf ft ff r h1 h2
  cases first : r 137 with
  | false =>
    cases second : r 105 with
    | false => exact ff r h1 h2 first second
    | true => exact ft r h1 h2 first second
  | true =>
    cases second : r 159 with
    | false => exact tf r h1 h2 first second
    | true => exact tt r h1 h2 first second

end OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H2_R2_H2_R1
