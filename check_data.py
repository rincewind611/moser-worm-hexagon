"""Confirms that the Lean data in lean/data/hexagon/ is exactly what de Winter's converter makes from the certificate. No Lean needed.
Python 3.9 or later, standard library only; about a minute. The 700 pieces are grouped into files differently, so the joined contents are compared."""
import subprocess, sys, tempfile
from pathlib import Path
here = Path(__file__).resolve().parent

def joined(folder, files):
    """First line of each file: number of the first piece, number of pieces, then the shape data. The pieces follow, in order."""
    shape, done, body = None, 0, []
    for k in range(files):
        lines = (folder/f'{k}.txt').read_text().rstrip('\n').split('\n')
        first, count, *rest = lines[0].split()
        assert shape in (None, rest) and int(first) == done, 'file header'
        shape = rest; done += int(count); body += lines[1:]
    return shape, done, body

with tempfile.TemporaryDirectory() as tmp:
    subprocess.run([sys.executable, '-B', str(here/'lean/tools/convert.py'), str(here/'certificate/hexagon_cover.json.xz'), tmp, '4'], check=True)
    new = joined(Path(tmp), 4)
old = joined(here/'lean/data/hexagon', 28)
assert old[1] == 700 and old == new, 'the data does not match the certificate'
print(f'PASS. 700 pieces, {len(old[2])} lines, identical to the converted certificate.')
