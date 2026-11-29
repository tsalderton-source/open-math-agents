"""Fetch the authors' public graph6 inputs and verify each original Git blob ID."""
import hashlib
import json
from pathlib import Path
from urllib.request import urlopen
from urllib.parse import quote

root = Path(__file__).resolve().parent
out = root / 'data'
out.mkdir(exist_ok=True)
base = 'https://raw.githubusercontent.com/rkingan/m3c/master/g6-output/minimally-3-connected/'
for row in json.loads((root/'catalogue.json').read_text()):
    name = row['name']
    target = out/name
    if target.exists():
        raw = target.read_bytes()
    else:
        with urlopen(base+quote(name),timeout=40) as response:
            raw = response.read()
    blob = b'blob '+str(len(raw)).encode()+b'\0'+raw
    if hashlib.sha1(blob).hexdigest() != row['sha']:
        raise ValueError(f'Input differs from the published graph record: {name}')
    if not target.exists():
        target.write_bytes(raw)
print('Verified all graph6 inputs.')
