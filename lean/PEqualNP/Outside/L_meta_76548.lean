import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_76548
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [6, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [1, 18]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [8, 21]⟩, ⟨.or, [22, 23]⟩, ⟨.and, [19, 24]⟩, ⟨.or, [20, 25]⟩], 26⟩
theorem earlier (C : Circuit) (n : ℕ)
    (h : ∀ j : Fin C.gates.length, ∀ i ∈ (NestedCover.gateAt C j.val).inputs, i < n+j.val) :
    NestedCover.ReadsBack n C := fun j hj => h ⟨j,hj⟩
theorem checked : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12552429840 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, earlier witness 12 (by decide +kernel), by decide, by decide +kernel⟩
  simp [Monotone2, witness] <;> decide
end PEqualNP.Outside.L_meta_76548

theorem PEqualNP.Outside.L_meta_76548 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12552429840 (6 * i.val + j.val)) C := @PEqualNP.Outside.L_meta_76548.checked
