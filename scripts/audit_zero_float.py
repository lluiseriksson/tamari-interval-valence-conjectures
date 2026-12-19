import ast
import sys
from pathlib import Path

BANNED_CALLS = {"float", "complex"}
BANNED_MODS = {"math", "numpy", "scipy", "mpmath", "cmath", "random", "statistics"}

def audit_file(path: Path):
    src = path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(path))
    float_consts = 0
    truedivs = 0
    banned_refs = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_consts += 1
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            truedivs += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in BANNED_CALLS:
            banned_refs += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in BANNED_MODS:
                    banned_refs += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in BANNED_MODS:
                banned_refs += 1
    return float_consts, truedivs, banned_refs

def main():
    targets = [Path(p) for p in sys.argv[1:]]
    if not targets:
        targets = [Path("scripts/verify_zero_float.py"), *sorted(Path("tests").glob("test_*.py"))]
    total = [0, 0, 0]
    for p in targets:
        fc, td, br = audit_file(p)
        print(f"{p}: float_consts={fc}, truedivs={td}, banned_refs={br}")
        total[0] += fc
        total[1] += td
        total[2] += br
    t = tuple(total)
    print(f"TOTAL_AST={t}")
    if t != (0, 0, 0):
        sys.exit(1)

if __name__ == "__main__":
    main()
