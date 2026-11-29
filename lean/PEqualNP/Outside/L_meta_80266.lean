import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_80266
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [0, 13]⟩, ⟨.and, [6, 14]⟩, ⟨.or, [5, 13]⟩, ⟨.and, [7, 16]⟩, ⟨.and, [8, 12]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [19, 20]⟩, ⟨.and, [9, 21]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [5, 23]⟩, ⟨.and, [10, 24]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [19, 26]⟩, ⟨.and, [11, 27]⟩, ⟨.or, [15, 17]⟩, ⟨.or, [18, 29]⟩, ⟨.or, [22, 30]⟩, ⟨.or, [25, 31]⟩, ⟨.or, [28, 32]⟩], 33⟩
theorem earlier (C : Circuit) (n : ℕ)
    (h : ∀ j : Fin C.gates.length, ∀ i ∈ (NestedCover.gateAt C j.val).inputs, i < n+j.val) :
    NestedCover.ReadsBack n C := fun j hj => h ⟨j,hj⟩
theorem checked : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 54084733641 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, earlier witness 12 (by decide +kernel), by decide, by decide +kernel⟩
  simp [Monotone2, witness] <;> decide
end PEqualNP.Outside.L_meta_80266

theorem PEqualNP.Outside.L_meta_80266 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 54084733641 (6 * i.val + j.val)) C := @PEqualNP.Outside.L_meta_80266.checked
